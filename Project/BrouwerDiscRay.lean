import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Continuous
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

variable (f : C(D, D)) (hf : ∀ x, f x ≠ x)

-- единичный вектор вектора `x - (f x)`: `(x - f x) / ‖x - f x‖`
noncomputable def ray_dir (x : D) : ℂ := ((x : ℂ) - f x) • ‖(x : ℂ) - f x‖⁻¹

-- `t ∈ ℝ`, для которого луч `x + t * ray_dir` пересекается с окружностью
def ray_t (x : D) : ℝ :=
  sorry

-- точка пересечения луча из `f x` через `x` с окружностью, `x + t v`
def ray (x : D) : Circle := by
  sorry

-- отображение `ray` непрерывно
theorem ray_continuous : Continuous ray := by
  sorry

-- на границе диска `ray` -- тождественное отображение
theorem ray_circleToD (z : Circle) :
    ray (circleToD z) = z := by
  sorry

-- Ретракция `x ↦ ray f x` диска на окружность (вдоль `circleToD`)
def retractionOfNoFixedPoint : Retraction circleToD where
  r := ⟨ray, ray_continuous⟩
  retract := ContinuousMap.ext ray_circleToD
