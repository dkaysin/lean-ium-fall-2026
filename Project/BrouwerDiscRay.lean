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

-- `‖v‖ = 1`, так как `x - f x ≠ 0`
theorem norm_ray_dir (x : D) (hx : f x ≠ x) : ‖ray_dir f x‖ = 1 := by
  have h : ‖(x : ℂ) - f x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hx (Subtype.ext h.symm))
  simp [ray_dir, h]

-- найдем `t ∈ ℝ`, для которого луч `x + t * ray_dir` пересекается с окружностью
-- нам нужно решить уравнение `‖x + t v‖² = 1`
-- это `t² + 2 ⟪x, v⟫ t + ‖x‖² = 1`, где скалярное произведение берем в `ℝ^2`
noncomputable def ray_b (x : D) : ℝ := inner ℝ (x : ℂ) (ray_dir f x)
-- `‖x + t v‖² = 1` -- это уравнение `t² + 2 b t + ‖x‖² - 1 = 0`
-- вычислим (дискриминант / 4):
noncomputable def ray_disc (x : D) : ℝ := ray_b f x ^ 2 + 1 - ‖(x : ℂ)‖ ^ 2

-- заметим: дискриминант неотрицателен, так как `‖x‖ ≤ 1`
-- больший корень: `t = -b + √(b² + 1 - ‖x‖²)`
noncomputable def ray_t (x : D) : ℝ := -ray_b f x + √(ray_disc f x)

-- точка пересечения луча из `f x` через `x` с окружностью, как комплексное число: `x + t v`
noncomputable def ray_point (x : D) : ℂ := (x : ℂ) + ray_t f x • ray_dir f x

-- точка `x + t v` лежит на окружности
theorem norm_ray_point (x : D) (hfx : f x ≠ x) : ‖ray_point f x‖ = 1 := by
  sorry

-- число и доказательство, что его модуль равен 1
def toCircle (w : ℂ) (hw : ‖w‖ = 1) : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩

-- отображение `D → S¹`: `ray_point` как точка окружности
noncomputable def ray (x : D) : Circle :=
  toCircle (ray_point f x) (norm_ray_point f x (hf x))

-- отображение `ray` непрерывно
theorem ray_continuous : Continuous (ray f hf) := by
  sorry

-- на границе диска `ray` -- тождественное отображение
theorem ray_circleToD (z : Circle) : ray f hf (circleToD z) = z := by
  sorry

-- Ретракция `x ↦ ray f x` диска на окружность (вдоль `circleToD`)
noncomputable def retractionOfNoFixedPoint : Retraction circleToD where
  r := ⟨ray f hf, ray_continuous f hf⟩
  retract := ContinuousMap.ext (ray_circleToD f hf)
