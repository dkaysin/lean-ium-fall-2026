import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Project.Retraction


-- ## Определения

def D : Set ℂ := {z | ‖z‖ ≤ 1}

-- В качестве окружности `S¹` используем `Circle` из Mathlib

-- Вложение окружности в диск
def circleToD : C(Circle, D) where
  toFun z := ⟨z, (Circle.norm_coe z).le⟩
  continuous_toFun := by fun_prop

-- ## Луч

section Ray

variable (f : C(D, D)) (hf : ∀ x, f x ≠ x)

-- Отображение `D → S¹`:
-- точка пересечения луча из `f x` через `x` с окружностью
noncomputable def ray (f : C(D, D)) (_hf : ∀ x, f x ≠ x) (x : D) : Circle :=
  sorry

-- отображение `ray` непрерывно
theorem ray_continuous : Continuous (ray f hf) := by
  sorry

-- на окружности `ray` -- тождественное отображение
theorem ray_circleToD (z : Circle) : ray f hf (circleToD z) = z := by
  sorry

-- Ретракция `x ↦ ray f x` диска на окружность (вдоль `circleToD`)
noncomputable def retractionOfNoFixedPoint : Retraction circleToD where
  r := ⟨ray f hf, ray_continuous f hf⟩
  retract := ContinuousMap.ext (ray_circleToD f hf)

end Ray
