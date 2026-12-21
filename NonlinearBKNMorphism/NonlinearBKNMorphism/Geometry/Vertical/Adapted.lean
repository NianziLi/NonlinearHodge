import NonlinearBKNMorphism.Geometry.Vertical.Smooth
import NonlinearBKNMorphism.Geometry.Vertical.Frames

/-!
# A smooth coordinate realization of the vertical connection

Here Γ is arbitrary. We choose the pure lift with vertical coefficient
zero on the (1,0) base directions and give the fiber its flat coordinate
connection. The horizontal fields may still have both vertical types.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vertical.Smooth

open Complex
variable {n m : ℕ}

abbrev Functions (n m : ℕ) := algebra (Model n m)

theorem base_derivative (j k : Fin n) :
    partial10 (baseAxis j) ((model n m).s k) = (if j = k then 1 else 0) := by
  apply Subtype.ext
  funext x
  change (partial10 (baseAxis j) (linear (baseCoord k))).val x = _
  rw [part10_linear]
  change (Pi.single j 1 : Fin n → ℂ) k = _
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl, Pi.single_eq_same]
    rfl
  · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h)]
    rfl

theorem linear_kills_anti (v : Model n m) (T : Model n m →L[ℂ] ℂ) :
    partial10 v (antiLinear T) = 0 := by
  apply Subtype.ext
  funext x
  exact part10_antiLinear v T x

theorem anti_base (j : Fin n) (k : Fin m) :
    partial01 (fiberAxis k) ((model n m).sb j) = 0 := by
  apply Subtype.ext
  funext x
  change (partial01 (fiberAxis k) (antiLinear (baseCoord j))).val x = _
  rw [part01_antiLinear]
  exact map_zero (starRingEnd ℂ)

open scoped ContDiff

def conjugate (f : Functions n m) : Functions n m := by
  refine ⟨fun x => starRingEnd ℂ (f.val x), ?_⟩
  have h : ContDiff ℝ ∞ f.val := f.property
  change ContDiff ℝ ∞ (Complex.conjCLE.toContinuousLinearMap ∘ f.val)
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp h

variable (Γ : Fin n → Fin m → Functions n m)

/-- The conjugate of the (0,1) lift used to realize ∂̄. -/
def horizontal (j : Fin n) : Fields (Functions n m) :=
  partial10 (baseAxis j) + ∑ i, conjugate (Γ j i) • partial01 (fiberAxis i)

theorem horizontal_base (j k : Fin n) :
    horizontal Γ j ((model n m).s k) = (if j = k then 1 else 0) := by
  rw [horizontal, add_apply, base_derivative, sum_apply]
  have h (i : Fin m) : partial01 (fiberAxis i) ((model n m).s k) = 0 :=
    anti_kills_linear _ _
  simp [h]

theorem horizontal_baseBar (j k : Fin n) :
    horizontal Γ j ((model n m).sb k) = 0 := by
  rw [horizontal, add_apply, sum_apply]
  have h : partial10 (baseAxis j) ((model n m).sb k) = 0 := linear_kills_anti _ _
  simp [h, anti_base]

theorem horizontal_fiber (j : Fin n) (i : Fin m) :
    horizontal Γ j ((model n m).z i) = 0 := by
  rw [horizontal, add_apply, sum_apply]
  have h (k : Fin m) : partial01 (fiberAxis k) ((model n m).z i) = 0 :=
    anti_kills_linear _ _
  simp only [h, smul_apply, smul_zero, Finset.sum_const_zero, add_zero]
  apply Subtype.ext
  funext x
  exact part10_linear (baseAxis j) (fiberCoord i) x

theorem horizontalBar_base (j k : Fin n) :
    (horizontalBar Γ j).val ((model n m).s k) = 0 :=
  (((model n m).anti_iff Γ _).mp (horizontalBar Γ j).property).1 k

theorem horizontalBar_baseBar (j k : Fin n) :
    (horizontalBar Γ j).val ((model n m).sb k) = (if j = k then 1 else 0) := by
  change (partial01 (baseAxis (m := m) j) + (model n m).field (Γ j) : Fields (Functions n m)) ((model n m).sb k) = _
  rw [add_apply, baseBar_derivative, Coordinates.field_baseBar, add_zero]

def lift : ((Fin n → Functions n m) × (Fin n → Functions n m)) →ₗ[Functions n m]
    Fields (Functions n m) where
  toFun t := (∑ j, t.1 j • horizontal Γ j) + ∑ j, t.2 j • (horizontalBar Γ j).val
  map_add' t u := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' a t := by simp [smul_add, Finset.smul_sum, smul_smul]

theorem lift_base (t) : (model n m).basePair (lift Γ t) = t := by
  apply Prod.ext
  · funext k
    change lift Γ t ((model n m).s k) = _
    simp [lift, sum_apply, horizontal_base, horizontalBar_base]
  · funext k
    change lift Γ t ((model n m).sb k) = _
    simp [lift, sum_apply, horizontal_baseBar, horizontalBar_baseBar]

theorem lift_pure (t) : (model n m).coeff Γ (lift Γ t) = 0 := by
  have h (j) : (model n m).coeff Γ (horizontal Γ j) = 0 := by
    funext i
    simp [Coordinates.coeff, horizontal_fiber, horizontal_baseBar]
  have hb (j) : (model n m).coeff Γ (horizontalBar Γ j).val = 0 :=
    (((model n m).anti_iff Γ _).mp (horizontalBar Γ j).property).2
  simp [lift, map_sum, h, hb]

def pureConnection : Horizontal ((model n m).chart Γ) :=
  (model n m).ofLift Γ (lift Γ) (lift_base Γ) (lift_pure Γ)

/-- A realized family of fiberwise connections, with arbitrary smooth Γ
in the splitting. Its vertical connection induces the canonical operator. -/
theorem smooth_vert01 (Z : ((model n m).chart Γ).anti) (W : ((model n m).chart Γ).V) :
    (pureConnection Γ).connection ((model n m).fiber Γ (pureConnection Γ) 0) Z W =
      ((model n m).chart Γ).dbar Z W := by
  apply Horizontal.vert01_induced_dbar
  refine (model n m).fiber_dolbeault Γ (pureConnection Γ) ?_ _ (fun _ _ => rfl)
  intro X
  have he : lift Γ ((model n m).basePair X.val) = 0 := X.property
  exact (lift_base Γ ((model n m).basePair X.val)).symm.trans
    (by rw [he, map_zero])

end NonlinearBKNMorphism.Vertical.Smooth
