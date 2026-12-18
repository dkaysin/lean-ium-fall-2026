import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples

/-!
# Окружность не односвязна

Используем `AddCircle 1 = ℝ / ℤ`.
В Mathlib есть накрытие `ℝ → ℝ / ℤ`.
Петля `t ↦ t mod 1` (один оборот) поднимается в `ℝ` из `0` в путь `t ↦ t`,
который заканчивается в `1`.
Постоянная петля поднимается в постоянный путь, который заканчивается в `0`.
Конец поднятого пути зависит только от гомотопического класса петли.
В односвязном пространстве все петли гомотопны, поэтому было бы `1 = 0` -- противоречие.
-/

open unitInterval  -- для `I = [0, 1]`

-- `ℝ / ℤ` не односвязна
theorem addCircle_not_simplyConnected : ¬ SimplyConnectedSpace (AddCircle (1 : ℝ)) := by
  by_contra
  -- проекция на фактор `p : ℝ → ℝ / ℤ` -- накрытие
  let pi : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have cov : IsCoveringMap pi := AddCircle.isCoveringMap_coe (1 : ℝ)
  -- петля `t ↦ t mod 1` в точке `0 : ℝ / ℤ` -- один оборот вокруг окружности
  let gamma : Path (0 : AddCircle (1 : ℝ)) 0 := {
    toFun := fun t ↦ pi t
    continuous_toFun := by fun_prop
    source' := by simp [pi]
    target' := by simp [pi, AddCircle.coe_period]
  }
  -- гомотопические классы петли `gamma` и постоянной петли с началом и концом в `0`
  let gammaClass := Path.Homotopic.Quotient.mk gamma
  let reflClass := Path.Homotopic.Quotient.refl (0 : AddCircle (1 : ℝ))
  -- точка `0` в слое `p⁻¹(0)`
  let p : pi ⁻¹' {0} := ⟨0, AddCircle.coe_zero _⟩

  -- подъем `gamma` из `0` -- это путь `t ↦ t` в `ℝ`, он заканчивается в `1`
  -- `cov.monodromy gamma p` дает конец класса петель `gammaClass` с началом в точке `p`
  have h1 : (cov.monodromy gammaClass p : ℝ) = 1 := by
    -- путь `Gamma(t) = t` в `ℝ`
    let Gamma : C(I, ℝ) := ⟨fun t ↦ t, by fun_prop⟩
    -- подъем единственен: `Gamma` накрывает `gamma` и начинается в `0`
    have hGamma : Gamma = cov.liftPath gamma p rfl :=
      (cov.eq_liftPath_iff' _).mpr ⟨rfl, rfl⟩
    -- монодромия -- это `Gamma(1) = 1`
    exact (DFunLike.congr_fun hGamma 1).symm
  -- подъем постоянной петли -- постоянный путь, он заканчивается в `0`
  have h0 : (cov.monodromy reflClass p : ℝ) = 0 := by
    rw [cov.monodromy_refl]
    rfl

  -- в односвязном пространстве `gamma` гомотопна постоянной петле
  -- монодромия гомотопных петель одинакова, тогда `1 = 0`
  have heq : gammaClass = reflClass :=
    Quotient.sound (SimplyConnectedSpace.paths_homotopic gamma (Path.refl _))
  simp [heq, h0] at h1

-- адаптер для окружности `Circle`
theorem circle_not_simplyConnected : ¬ SimplyConnectedSpace Circle := by
  by_contra
  exact addCircle_not_simplyConnected
    (AddCircle.homeomorphCircle one_ne_zero).toHomotopyEquiv.simplyConnectedSpace
