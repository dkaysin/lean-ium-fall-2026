import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected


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

-- ## Ретракт односвязного пространства односвязен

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
