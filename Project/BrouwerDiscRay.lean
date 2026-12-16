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

-- точка окружности как точка диска -- это то же комплексное число
theorem circle_to_C (z : Circle) : ((circleToD z : D) : ℂ) = z := rfl

-- ## Пересечение луча с окружностью

open RealInnerProductSpace

-- Луч `x + t v`, `t ≥ 0`, с началом `‖x‖ ≤ 1` и направлением `‖v‖ = 1`.
-- Найдем `t`, при котором точка луча лежит на окружности: `‖x + t v‖² = 1`,
-- т.е. `t² + 2 ⟪x, v⟫ t + ‖x‖² - 1 = 0` (скалярное произведение в `ℝ²`).
-- Берем набольший корень `t = -⟪x, v⟫ + √(⟪x, v⟫² + 1 - ‖x‖²)`.
noncomputable def hit_t (x v : ℂ) : ℝ :=
  -⟪x, v⟫ + √(⟪x, v⟫ ^ 2 + 1 - ‖x‖ ^ 2)

-- при `‖x‖ ≤ 1` и `‖v‖ = 1` точка `x + t v` лежит на окружности
theorem hit_circle {x v : ℂ} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ = 1) :
    ‖x + hit_t x v • v‖ = 1 := by
  -- раскрываем `t = -⟪x, v⟫ + √y`, где `y = ⟪x, v⟫² + 1 - ‖x‖²` -- подкоренное выражение
  rw [hit_t]
  set y := ⟪x, v⟫ ^ 2 + 1 - ‖x‖ ^ 2
  -- подкоренное выражение неотрицательно, так как `‖x‖ ≤ 1`
  have hnNeg : 0 ≤ y := by
    have := sq_nonneg (⟪x, v⟫)
    have := norm_nonneg x
    nlinarith
  have hs : √y ^ 2 = y := Real.sq_sqrt hnNeg
  -- достаточно доказать `‖x + t v‖² = 1²`: обе части неотрицательны
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  -- квадрат нормы суммы: `‖x + t v‖² = ‖x‖² + 2 ⟪x, t v⟫ + ‖t v‖²`
  rw [norm_add_sq_real]
  -- выносим скаляр: `⟪x, t v⟫ = t ⟪x, v⟫`
  rw [real_inner_smul_right]
  -- `‖t v‖ = ‖t‖ ‖v‖ = ‖t‖`, так как `‖v‖ = 1`
  rw [norm_smul, hv, mul_one]
  -- `‖t‖² = |t|² = t²`
  rw [Real.norm_eq_abs, sq_abs]
  nlinarith

-- если `x` на окружности и `v` смотрит наружу (`⟪x, v⟫ ≥ 0`), то `t = 0`
theorem circle_hit_t_zero {x v : ℂ} (hx : ‖x‖ = 1) (hb : 0 ≤ ⟪x, v⟫) :
    hit_t x v = 0 := by
  rw [hit_t, hx]
  rw [one_pow, add_sub_cancel_right, Real.sqrt_sq hb, neg_add_cancel]

-- ## Луч

variable (f : C(D, D)) (hf : ∀ x, f x ≠ x)

-- единичный вектор вектора `x - (f x)`: `(x - f x) / ‖x - f x‖`
noncomputable def ray_dir (x : D) : ℂ := ‖(x : ℂ) - f x‖⁻¹ • ((x : ℂ) - f x)

-- `‖v‖ = 1`, так как `x - f x ≠ 0`
theorem norm_ray_dir (x : D) (hfx : f x ≠ x) : ‖ray_dir f x‖ = 1 := by
  have h : ‖(x : ℂ) - f x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hfx (Subtype.ext h.symm))
  simp [ray_dir, h]

-- точка пересечения луча из `f x` через `x` с окружностью, как комплексное число: `x + t v`
noncomputable def ray_point (x : D) : ℂ := (x : ℂ) + hit_t x (ray_dir f x) • ray_dir f x

-- точка `x + t v` лежит на окружности: `‖x‖ ≤ 1` и `‖v‖ = 1`
theorem norm_ray_point (x : D) (hfx : f x ≠ x) : ‖ray_point f x‖ = 1 :=
  hit_circle x.property (norm_ray_dir f x hfx)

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
  unfold ray_point hit_t
  fun_prop

-- отображение `ray` непрерывно: это `ray_point` со значениями в подпространстве `Circle ⊆ ℂ`
theorem ray_continuous : Continuous (ray f hf) :=
  (ray_point_continuous f hf).codRestrict (ray_point_mem_circle f hf)

-- на границе диска `ray` -- тождественное отображение
-- на окружности направление `v` смотрит наружу: `⟪z, v⟫ ≥ 0`
theorem inner_ray_dir_nonneg (z : Circle) : 0 ≤ ⟪(z : ℂ), ray_dir f (circleToD z)⟫ := by
  set w : ℂ := (f (circleToD z) : ℂ)
  -- неравенство Коши-Буняковского
  have hcs := real_inner_le_norm (z : ℂ) w
  rw [Circle.norm_coe, one_mul] at hcs
  have hw : ‖w‖ ≤ 1 := (f (circleToD z)).property
  unfold ray_dir
  rw [circle_to_C]
  -- `⟪z, v⟫ = ‖z - f z‖⁻¹ ⟪z, z - f z⟫`
  rw [real_inner_smul_right]
  -- первый множитель неотрицателен
  have ha : 0 ≤ ‖(z : ℂ) - w‖⁻¹ := by positivity
  -- второй: `⟪z, z - f z⟫ = ‖z‖² - ⟪z, f z⟫ = 1 - ⟪z, f z⟫ ≥ 0`
  have hb : 0 ≤ ⟪(z : ℂ), (z : ℂ) - w⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, Circle.norm_coe]
    linarith
  apply mul_nonneg ha hb

-- на окружности `ray_point z = z` (равенство комплексных чисел)
theorem ray_point_circleToD (z : Circle) : ray_point f (circleToD z) = z := by
  -- направление `v` смотрит наружу
  have hb : 0 ≤ ⟪(z : ℂ), ray_dir f (circleToD z)⟫ := inner_ray_dir_nonneg f z
  -- `ray_point z = z + t • v`
  rw [ray_point, circle_to_C]
  set t := hit_t z (ray_dir f (circleToD z))
  have ht : t = 0 := circle_hit_t_zero (Circle.norm_coe z) hb
  -- `z + t * v = z + 0 * v = z`
  rw [ht]
  simp

-- на границе диска `ray` -- тождественное отображение:
-- точки окружности равны, если равны соответствующие комплексные числа
theorem ray_circleToD (z : Circle) : ray f hf (circleToD z) = z :=
  Circle.ext (ray_point_circleToD f z)

-- Ретракция `x ↦ ray f x` диска на окружность (вдоль `circleToD`)
noncomputable def retractionOfNoFixedPoint : Retraction circleToD where
  r := ⟨ray f hf, ray_continuous f hf⟩
  retract := ContinuousMap.ext (ray_circleToD f hf)
