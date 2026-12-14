/-!
# Seminar 7
Axioms and computation. Quotients.
-/

namespace sem07

/- Propositional extensionality -/

#check_failure (rfl : True = (True ∧ True))

example : True ↔ (True ∧ True) :=
  ⟨λ _ ↦ ⟨trivial, trivial⟩, λ _ ↦ trivial⟩

#print propext

theorem thm₁ {P : Prop → Prop} (h : a ↔ b) : P a ↔ P b := by
  replace h := propext h
  rw [h]

#print axioms thm₁
#print thm₁

theorem thm₂ {P : Prop → Prop} (h : a ↔ b) : P a ↔ P b := by
  rw [h]

#print axioms thm₂
#print thm₂


/- Functional extensionality -/

def f  (n : Nat) := n
def g  (n : Nat) := 0 + n
def g' (n : Nat) := n + 0

#check_failure (rfl : f = g)
#check (rfl : f = g')

theorem f_eq_g_ext (n : Nat) : f n = g n := by
  induction n <;> simp [f, g]

#check funext

theorem f_eq_g : f = g :=
  funext f_eq_g_ext

#print axioms f_eq_g

theorem f_eq_g' : f = g := by
  funext
  apply f_eq_g_ext

-- The type of all subsets of a type A
def Set (α : Type) : Type := α → Prop
def mem (a : α) (x : Set α) : Prop := x a
infix:50 (priority := high) "∈" => mem

theorem set_ext (h : ∀ a : α, a ∈ x ↔ a ∈ y) : x = y :=
  funext (λ a ↦ propext (h a))


/- Quotients -/

#print Quot

def mod7Rel (x y : Nat) : Prop := x % 7 = y % 7

#check Quot mod7Rel
#check (Quot.mk mod7Rel 4)

#print Quot.ind
#print Quot.lift

def decide_mod7Rel (x : Nat) : Bool := x % 7 = 0

theorem decide_mod7Rel_respects (a b : Nat) (h : mod7Rel a b) : decide_mod7Rel a = decide_mod7Rel b := by
  simp only [mod7Rel, decide_mod7Rel] at *
  rw [h]

#check (Quot.lift decide_mod7Rel decide_mod7Rel_respects)

example (a : Nat) :
  Quot.lift decide_mod7Rel decide_mod7Rel_respects (Quot.mk mod7Rel a) =
  decide_mod7Rel a :=
  rfl

#check (rfl : mod7Rel 4 11)
#check_failure (rfl : Quot.mk mod7Rel 4 = Quot.mk mod7Rel 11)

#print Quot.sound

theorem eq_4_11_mod7 : Quot.mk mod7Rel 4 = Quot.mk mod7Rel 11 := by
  apply Quot.sound
  rfl

#print axioms eq_4_11_mod7
#print funext

#print Setoid

instance NatMod7 : Setoid Nat where
  r := mod7Rel
  iseqv := {
    refl := by intro; rfl
    symm := by simp only [mod7Rel]; intro x y h; symm; apply h
    trans := by simp only [mod7Rel]; intro x y z h₁ h₂; apply Eq.trans h₁ h₂
  }

#check (rfl : 4 ≈ 11)

#print Quotient
#check Quotient.mk NatMod7 4


/- Choice -/

#print Nonempty

example (α : Type) : Nonempty α ↔ ∃ _ : α, True :=
  ⟨λ ⟨x⟩ ↦ ⟨x, trivial⟩, λ ⟨x, _⟩ ↦ ⟨x⟩⟩

#print Classical.choice

noncomputable def indefiniteDescription
  {p : α → Prop} (h : ∃ x : α, p x) : {x : α // p x} :=
  Classical.choice (let ⟨x, px⟩ := h; ⟨⟨x, px⟩⟩)

#print axioms indefiniteDescription

noncomputable def choose {p : α → Prop} (h : ∃ x, p x) : α :=
  (indefiniteDescription h).val

theorem choose_spec {p : α → Prop} (h : ∃ x, p x) : p (choose h) :=
  (indefiniteDescription h).property


/- Diaconescu's theorem -/

theorem em (p : Prop) : p ∨ ¬ p :=
  let U (x : Prop) := (x =  True) ∨ p
  let V (x : Prop) := (x = False) ∨ p
  have exU : ∃ x : Prop, U x := ⟨True, Or.inl rfl⟩
  have exV : ∃ x : Prop, V x := ⟨False, Or.inl rfl⟩
  let u : Prop := choose exU
  let v : Prop := choose exV
  have u_spec : U u := choose_spec exU
  have v_spec : V v := choose_spec exV
  have not_uv_or_p : u ≠ v ∨ p :=
    sorry
  have p_to_uv : p → u = v := by
    sorry
  sorry

#print axioms em
#check Classical.em
#print Classical.em
#print axioms Classical.em

theorem propComplete (p : Prop) : p = True ∨ p = False :=
  match em p with
  | .inl hp =>
    Or.inl (propext (Iff.intro (λ _ ↦ True.intro) (λ _ ↦ hp)))
  | .inr hn =>
    Or.inr (propext (Iff.intro hn False.elim))


/- Decidable -/

#print Decidable
#print Decidable.em

example : 2 + 2 ≠ 5 := by decide

#print DecidableEq

example (n m : Nat) : n = m ∨ n ≠ m := by apply Decidable.em

#print ite

def foo (n m : Nat) : Nat :=
  if n = m then 0 else n + m


/- Native evaluation -/

-- set_option maxRecDepth 5000

theorem big_list_sum : (List.range 1_001).sum = 500_500 := by
  -- decide
  decide +native

#print axioms big_list_sum
#print big_list_sum._native.decide.ax_1_1


/- sorry -/

#check sorryAx

theorem bad : False := sorry

#print axioms bad


/- Summary

Kernel primitive type constructions:
- Universes: Sort u : Sort (u + 1)
- Dependent functions: (x : α) → β x
- Inductive types and families
- Quotient types: Quot r

Import kernel principles:
- Non-cumulativity of Sorts
- Definitional proof irrelevance
- Impredicativity of Prop
- Restricted elimination from Prop

Standrad library logical axioms are:
- propext {a b : Prop} : (a ↔ b) → a = b
- Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} :
    r a b → Quot.mk r a = Quot.mk r b
- Classical.choice.{u} {α : Sort u} : Nonempty α → α

Derived principles:
- funext.{u, v} {α : Sort u} {β : α → Sort v}
    {f g : (x : α) → β x} (h : ∀ (x : α), f x = g x) : f = g
  follows from Quot.sound
- Classical.em (p : Prop) : p ∨ ¬p
  follows from propext, Quot.sound and Classical.choice

Additional axioms:
- sorryAx.{u} (α : Sort u) (synthetic : Bool) : α
- Native evaluation axioms
-/

end sem07


/-!
# Exercises
-/

open Classical

section hw

  /-! ## Задание 1 -/

  noncomputable example {f : α → β} (hf : Function.Surjective f) :
      {g : β → α // Function.RightInverse g f} := by
    -- unfold Function.Surjective at hf
    let g : β → α := λ b ↦ choose (hf b)
    refine ⟨g, ?_⟩
    -- unfold Function.RightInverse Function.LeftInverse
    intro b
    exact choose_spec (hf b)

  /-! ## Задание 2 -/

  def choice_from_surjective_right_inverse {α : Type}
      (h : ∀ {α β : Type}  {f : α → β}, Function.Surjective f →
          {g : β → α // Function.RightInverse g f}) :
      Nonempty α → α := by
    have f : α → Unit := λ _ ↦ ()
    intro ha
    have hf : Function.Surjective f := by
      unfold Function.Surjective
      intro b
      obtain ⟨a⟩ := ha
      exact ⟨a, rfl⟩ -- любой элемент Unit это ()
    have hg : {g : Unit → α // Function.RightInverse g f} := h hf
    exact hg.val ()

  /--
  info: 'choice_from_surjective_right_inverse' does not depend on any axioms
  -/
  #guard_msgs in
  #print axioms choice_from_surjective_right_inverse

  inductive step : List Bool → List Bool → Prop where
  | cancel (u v : List Bool) : step (u ++ false :: true :: v) (u ++ v)

  def B : Type := Quot step

  -- helper: constructir
  def B.mk (u : List Bool) : B := Quot.mk step u

  -- Equivalence class of empty list is 1
  instance : OfNat B 1 where
    ofNat := Quot.mk step []

  /-! ## Задание 3 -/

  -- helper: v ~ v' → (u ++ v) ~ (u ++ v')
  theorem concatLists_left (u : List Bool) {v v' : List Bool} (h : step v v') :
      step (u ++ v) (u ++ v') := by
    induction h with
    | cancel a b =>
      rw [← List.append_assoc, ← List.append_assoc]
      exact step.cancel (u ++ a) b

  -- helper: u ~ u' → (u ++ v) ~ (u' ++ v)
  theorem concatLists_right {u u' : List Bool} (v : List Bool) (h : step u u') :
      step (u ++ v) (u' ++ v) := by
    induction h with
    | cancel a b =>
      rw [List.append_assoc, List.append_assoc]
      exact step.cancel a (b ++ v)

  -- Lift list contactenation to B
  instance : Mul B where
    mul x y := Quot.lift
      (
        -- берём слово u, представляющее x
        fun u => Quot.lift
          -- Берём слово v, представляющее y
          -- склеиваем и возвращаем класс эквивалентности
          (fun v => Quot.mk step (u ++ v))
          -- проверим корректность по y, т.е. что step v v' → [u ++ v] = [u ++ v']
          (fun _ _ h => Quot.sound (concatLists_left u h))
          y
      )
      (
        -- проверим корректность по x
        -- заменяем класс y на конкретное слово v
        -- После этого обе стороны вычисляются: [u ++ v] и [u' ++ v].
        fun _ _ h => by
          induction y using Quot.ind with
          | mk v => exact Quot.sound (concatLists_right v h)
      )
      x

  /-! ## Задание 4 -/

  theorem B.mul_assoc (x y z : B) : x * y * z = x * (y * z) := by
    induction x using Quot.ind with
    | mk u =>
    induction y using Quot.ind with
    | mk v =>
    induction z using Quot.ind with
    | mk w =>
      show Quot.mk step (u ++ v ++ w) = Quot.mk step (u ++ (v ++ w))
      simp

  /-! ## Задание 5 -/

  theorem B.mul_one (x : B) : x * 1 = x := by
    induction x using Quot.ind with
    | mk u =>
      show Quot.mk step (u ++ []) = Quot.mk step u
      simp

  /-! ## Задание 6 -/

  example (x : B) : 1 * x = x := by
    induction x using Quot.ind with
    | mk u =>
      show Quot.mk step ([] ++ u) = Quot.mk step u
      simp

  def L : B := Quot.mk step [false]
  def R : B := Quot.mk step [true]

  /-! ## Задание 7 -/

  -- helper: произведение классов -- это класс произведения слов
  theorem B_mk_mul (u v : List Bool) : B.mk u  * B.mk v = B.mk (u ++ v) := rfl

  example : L * R = 1 := by
    rw [L, R, <- B.mk, <- B.mk, B_mk_mul]
    show B.mk [false, true] = B.mk []
    apply Quot.sound
    exact step.cancel [] []

  /-! ## Задание 8 -/

  -- helper: шаг расчета инварианта
  def invarStep : Nat × Nat → Bool → Nat × Nat
    | (m, n),     false => (m, n + 1)
    | (m, 0),     true  => (m + 1, 0)
    | (m, n + 1), true  => (m, n)

  -- helper: для слова введем инвариант, который считает количество неспаренных true и false
  def wordInvar (u : List Bool) : Nat × Nat :=
    u.foldl invarStep (0, 0)

  -- helper: докажем, что инвариант не меняется при step
  theorem wordInvar_step (u v : List Bool) (h : step u v) :
      wordInvar u = wordInvar v := by
    induction h with
    | cancel a b =>
      simp only [wordInvar, List.foldl_append, List.foldl_cons]
      rfl

  -- helper: тогда можем задать инвариант класса
  def B.invar : B → Nat × Nat := Quot.lift wordInvar wordInvar_step

  example : R * L ≠ 1 := by
    intro h
    have hRLi : B.invar (R * L) = (1, 1) := rfl
    have h1i : B.invar 1 = (0, 0) := rfl
    have heqi : (R * L).invar = B.invar 1 := congrArg B.invar h
    rw [hRLi] at heqi; rw [h1i] at heqi
    cases heqi

  /-! ## Задание 9 -/

  instance : Pow B Nat where
    pow :=
      let rec pow' b
        | 0     => 1
        | n + 1 => (pow' b n) * b
      pow'

  example (x : B) : ∃ m n : Nat, x = R ^ m * L ^ n := by
    sorry

  /-! ## Задание 10 -/

  -- helper: умножение справа на букву -- это один шаг invarStep
  theorem invar_mul_letter (x : B) (c : Bool) :
      (x * B.mk [c]).invar = invarStep x.invar c := by
    induction x using Quot.ind with
    | mk u => exact List.foldl_append ..

  -- helper: инвариант R^m
  theorem invar_R_pow (m : Nat) : (R ^ m).invar = (m, 0) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show R ^ (m + 1) = R ^ m * B.mk [true] from rfl, invar_mul_letter, ih]
      rfl

  -- helper: умножение справа на L^n увеличивает вторую координату на n
  theorem invar_mul_L_pow (x : B) (a b n : Nat) (h : x.invar = (a, b)) :
      (x * L ^ n).invar = (a, b + n) := by
    induction n with
    | zero =>
      rw [show L ^ 0 = 1 from rfl, B.mul_one]
      exact h
    | succ n ih =>
      rw [show L ^ (n + 1) = L ^ n * B.mk [false] from rfl, ← B.mul_assoc,
        invar_mul_letter, ih]
      rfl

  -- helper: инвариант класса в нормальной форме
  theorem normFormInvar (m n : Nat) : (R ^ m * L ^ n).invar = (m, n) := by
    have hI := invar_mul_L_pow _ m 0 n (invar_R_pow m)
    rw [hI, Nat.zero_add]

  example (m n m' n' : Nat) :
      R ^ m * L ^ n = R ^ m' * L ^ n' →
      m = m' ∧ n = n' := by
    intro h
    have hI := congrArg B.invar h
    rw [normFormInvar, normFormInvar] at hI
    simp at hI
    exact hI

end hw
