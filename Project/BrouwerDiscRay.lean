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

-- все точки `ray_point` лежат на окружности
theorem ray_point_mem_circle (hf : ∀ x, f x ≠ x) :
    ∀ x, ray_point f x ∈ Submonoid.unitSphere ℂ :=
  fun x ↦ mem_sphere_zero_iff_norm.mpr (norm_ray_point f x (hf x))

-- отображение `D → S¹`: `ray_point` с ограниченной на окружность областью значений
-- (`Circle` -- это подтип `ℂ`, состоящий из чисел с модулем 1)
noncomputable def ray : D → Circle :=
  Set.codRestrict (ray_point f) (Submonoid.unitSphere ℂ) (ray_point_mem_circle f hf)

-- направление `v` непрерывно зависит от `x`
theorem ray_dir_continuous (hf : ∀ x, f x ≠ x) : Continuous (ray_dir f) := by
  have h : ∀ x : D, ‖(x : ℂ) - f x‖ ≠ 0 := fun x ↦
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hf x (Subtype.ext h.symm))
  unfold ray_dir
  fun_prop

-- точка `x + t v` непрерывно зависит от `x`
theorem ray_point_continuous (hf : ∀ x, f x ≠ x) : Continuous (ray_point f) := by
  have hv := ray_dir_continuous f hf
  unfold ray_point ray_t ray_disc ray_b
  fun_prop

-- отображение `ray` непрерывно: это `ray_point` со значениями в подпространстве `Circle ⊆ ℂ`
theorem ray_continuous : Continuous (ray f hf) :=
  (ray_point_continuous f hf).codRestrict (ray_point_mem_circle f hf)

-- на границе диска `ray` -- тождественное отображение
theorem ray_circleToD (z : Circle) : ray f hf (circleToD z) = z := by
  sorry

-- Ретракция `x ↦ ray f x` диска на окружность (вдоль `circleToD`)
noncomputable def retractionOfNoFixedPoint : Retraction circleToD where
  r := ⟨ray f hf, ray_continuous f hf⟩
  retract := ContinuousMap.ext (ray_circleToD f hf)
