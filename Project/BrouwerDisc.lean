import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Теорема Брауэра о неподвижной точке для диска

Всякое непрерывное отображение замкнутого диска `D = {z : ‖z‖ ≤ 1} ⊆ ℂ` в себя
имеет неподвижную точку.

### Идея доказательства.

Если $f(x) \ne x$ для всех $x \in D$,
то луч из $f(x)$ через $x$ пересекает окружность $S^1$ в точке $r(x)$.
Отображение $r : D \to S^1$ непрерывно и тождественно на $S^1$,
то есть $S^1$ -- ретракт $D$.
Ретракт односвязного пространства односвязен.
Диск выпуклый, поэтому односвязен, но окружность не односвязна.

### Предварительный план

1. Диск `D` односвязен.
2. Окружность не односвязна.
3. Ретракт непустого односвязного пространства односвязен.
4. Не существует ретракции `D → S¹`.
5. Если `f : D → D` не имеет неподвижных точек, то формула луча задает ретракцию `D → S¹`.
6. Теорема Брауэра.

### Что есть в Mathlib

- `AddCircle`
- `Path`
- `SimplyConnectedSpace`
- `Convex.contractibleSpace`

NB! в v4.35 Mathlib'а добавили ряд полезных лемм про фундаментальную группу окружности:
- Topology/Covering/FundamentalGroupCircle.lean
- Topology/Homotopy/Lifting.lean
Из них будет проще вывести, например, что окружность не односвязна.
Текущий проект фиксирует v4.34.
-/


-- ## 0. Определения

def D : Set ℂ := {z | ‖z‖ ≤ 1}

-- В качестве окружности `S¹` используем `Circle` из Mathlib

-- Вложение окружности в диск
def circleToD : C(Circle, D) where
  toFun z := ⟨z, (Circle.norm_coe z).le⟩
  continuous_toFun := by fun_prop

-- Ретракция вдоль вложения `i : A → X`: непрерывное `r : X → A` с `r ∘ i = id`
structure Retraction {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (i : C(A, X)) where
  r : C(X, A)
  retract : r.comp i = ContinuousMap.id A

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {i : C(A, X)}

-- `r ∘ i = id` поточечно
theorem Retraction.retract_pointwise (ρ : Retraction i) (a : A) : ρ.r (i a) = a :=
  DFunLike.congr_fun ρ.retract a

-- ретракция сюръективна
theorem Retraction.surjective (ρ : Retraction i) : Function.Surjective ρ.r := by
  intro a
  exact ⟨i a, ρ.retract_pointwise a⟩

-- ## 1. Диск `D` односвязен

-- D -- выпуклое подмножество
theorem D_convex : Convex ℝ D := by
  intro x hx y hy a b ha hb hab
  rw [D, Set.mem_ofPred_eq] at hx hy
  calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ :=
    norm_add_le _ _
    _ = a * ‖x‖ + b * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by simpa

-- непустое выпуклое подмножество стягиваемо, значит односвзяно
instance D_simplyConnected : SimplyConnectedSpace D := by
  have hne : D.Nonempty := by
    have h0 : 0 ∈ D := by simp [D]
    exact ⟨0, h0⟩
  have : ContractibleSpace D := D_convex.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible D

-- ## 2. Окружность не односвязна

-- окружность `Circle` не односвязна
theorem circle_not_simplyConnected : ¬ SimplyConnectedSpace Circle := by
  sorry

-- ## 3. Ретракт односвязного пространства односвязен

open CategoryTheory FundamentalGroupoid

theorem Retraction.simplyConnectedSpace [SimplyConnectedSpace X] [Nonempty A]
    (ρ : Retraction i) : SimplyConnectedSpace A := by
  -- критерий односвязности:
  -- пространство односвязно ↔
  -- · линейно связно
  -- · между любыми двумя точками ровно один класс гомотопии
  rw [simply_connected_iff_paths_homotopic]
  constructor
  · exact Function.Surjective.pathConnectedSpace ρ.surjective ρ.r.continuous
  · intro a b
    constructor
    intro p q
    -- r ∘ i поднимается в фундаментальный группоид
    let i' := FundamentalGroupoid.map i
    let r' := FundamentalGroupoid.map ρ.r
    have hF : i' ⋙ r' = 𝟭 (FundamentalGroupoid A) := by
      rw [<-FundamentalGroupoid.map_comp, <-FundamentalGroupoid.map_id, ρ.retract]
    -- i' инъективен на морфизмах
    -- поэтому достаточно `i' p = i' q`
    have hFaith : i'.Faithful := Functor.Faithful.of_comp_eq hF
    apply i'.map_injective (X := ⟨a⟩) (Y := ⟨b⟩)
    -- а в односвязном `X` между `i a` и `i b` ровно один класс путей:
    -- выбираем представителей `γ₁ γ₂ : Path a b` классов `p q`
    obtain ⟨γ₁⟩ := p
    obtain ⟨γ₂⟩ := q
    -- классы равны, если представители гомотопны
    apply Quotient.sound
    -- пути `i ∘ γ₁` и `i ∘ γ₂` из `i a` в `i b` гомотопны, т.к. `X` односвязно
    exact SimplyConnectedSpace.paths_homotopic (γ₁.map i.continuous) (γ₂.map i.continuous)

-- ## 4. Не существует ретракции `D → S¹`

-- Не существует ретракции `D → S¹` вдоль `circleToD`
theorem no_nonempty_retraction : ¬ Nonempty (Retraction circleToD) := by
  intro h
  obtain ⟨ρ⟩ := h
  have hS : SimplyConnectedSpace Circle := ρ.simplyConnectedSpace
  exact circle_not_simplyConnected hS

-- ## 5. Отображение без неподвижных точек задает ретракцию `D → S¹`

variable (f : C(D, D)) (hf : ∀ x, f x ≠ x)

-- Отображение `D → S¹`:
-- точка пересечения луча из `f x` через `x` с окружностью.
def ray (x : D) : Circle :=
  sorry

-- отображение `ray` непрерывно
theorem ray_continuous : Continuous ray := by
  sorry

-- на окружности `ray` тождественное отображение
theorem ray_circleToD (z : Circle) :
    ray (circleToD z) = z := by
  sorry

-- Ретракция `x ↦ ray f x` диска на окружность (вдоль `circleToD`)
def retractionOfNoFixedPoint : Retraction circleToD where
  r := ⟨ray, ray_continuous⟩
  retract := ContinuousMap.ext ray_circleToD

-- ## 6. Теорема

-- от противного: пусть у `f` нет неподвижных точек
-- тогда формула луча задает ретракцию `D → S¹`
-- но такой ретракции не существует
theorem brouwer_disc (f : C(D, D)) : ∃x, f x = x := by
  by_contra h
  rw [not_exists] at h
  have r : Retraction circleToD := retractionOfNoFixedPoint
  have ner : Nonempty (Retraction circleToD) := Nonempty.intro r
  exact no_nonempty_retraction ner
