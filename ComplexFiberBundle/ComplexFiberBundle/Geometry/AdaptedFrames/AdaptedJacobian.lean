import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The transition cocycle of the holomorphic tangent sequence

In adapted coordinates, a change of chart has the form `(z,s) ↦ (φ(z,s), ψ(s))`.
The two coordinate horizontal lifts of the same base vector differ by a
vertical vector. This file computes it, including the minus sign in §3.1 of
Li–Sheng (arXiv:2602.13838v3). All derivatives are complex Fréchet derivatives.
The chart and base changes are used only through their derivatives at the
point in question, so local differentiability is sufficient.
-/

open Filter

namespace NonlinearHodge.PaperGeometry.AdaptedJacobian

variable {V W S T : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup T] [NormedSpace ℂ T]

/-- The vertical block of an invertible adapted derivative is itself invertible.
The inverse restricts the inverse derivative to vertical vectors. -/
def verticalEquiv (J : (V × S) ≃L[ℂ] (W × T)) (A : S ≃L[ℂ] T)
    (baseBlock : ∀ u, (J u).2 = A u.2) : V ≃L[ℂ] W :=
  let f := (ContinuousLinearMap.fst ℂ W T).comp
    (J.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ V S))
  let g := (ContinuousLinearMap.fst ℂ V S).comp
    (J.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ W T))
  ContinuousLinearEquiv.equivOfInverse f g (by
    intro z
    change (J.symm ((J (z, 0)).1, 0)).1 = z
    have h : ((J (z, 0)).1, 0) = J (z, 0) :=
      Prod.ext rfl (by rw [baseBlock]; simp)
    rw [h, J.symm_apply_apply]) (by
    intro w
    change (J ((J.symm (w, 0)).1, 0)).1 = w
    have hz : (J.symm (w, 0)).2 = 0 := by
      apply A.injective
      rw [← baseBlock, J.apply_symm_apply, map_zero]
    have h : ((J.symm (w, 0)).1, 0) = J.symm (w, 0) := Prod.ext rfl hz.symm
    rw [h, J.apply_symm_apply])

/-- Pull back the new coordinate horizontal lift of `A v`, and subtract the
old coordinate lift of `v`. The result is the vertical vector `−B⁻¹ C v`.
Here `C v` is the first component of the image of the old lift `(0,v)`. -/
theorem horizontal_difference (J : (V × S) ≃L[ℂ] (W × T)) (A : S ≃L[ℂ] T)
    (baseBlock : ∀ u, (J u).2 = A u.2) (v : S) :
    J.symm (0, A v) - (0, v) =
      (-((verticalEquiv J A baseBlock).symm ((J (0, v)).1)), 0) := by
  let B := verticalEquiv J A baseBlock
  let c := (J (0, v)).1
  have split : (-B.symm c, v) = (-B.symm c, 0) + (0, v) := by simp
  have lift_eq : J (-B.symm c, v) = (0, A v) := by
    apply Prod.ext
    · calc
        (J (-B.symm c, v)).1 = (J (-B.symm c, 0)).1 + (J (0, v)).1 := by
          rw [split, map_add, Prod.fst_add]
        _ = B (-B.symm c) + c := rfl
        _ = 0 := by simp
    · exact baseBlock _
  rw [← lift_eq, J.symm_apply_apply]
  apply Prod.ext <;> simp [B, c]

variable {φ : V × S → W} {ψ : S → T} {x : V × S}
  {J : (V × S) ≃L[ℂ] (W × T)} {A : S ≃L[ℂ] T}

/-- The lower left block vanishes since the second component depends only on
the base variable. The chain rule identifies the lower right block with Dψ. -/
theorem base_block
    (hJ : HasFDerivAt (fun p : V × S => (φ p, ψ p.2)) J.toContinuousLinearMap x)
    (hA : HasFDerivAt ψ A.toContinuousLinearMap x.2) (u : V × S) :
    (J u).2 = A u.2 := by
  have h := (hasFDerivAt_snd.comp x hJ).unique (hA.comp x hasFDerivAt_snd)
  exact DFunLike.congr_fun h u

/-- The upper left block is the derivative of the fiber-coordinate change
at fixed base coordinate. -/
theorem vertical_partial
    (hJ : HasFDerivAt (fun p : V × S => (φ p, ψ p.2)) J.toContinuousLinearMap x)
    (hA : HasFDerivAt ψ A.toContinuousLinearMap x.2) (z : V) :
    fderiv ℂ (fun z' => φ (z', x.2)) x.1 z = verticalEquiv J A (base_block hJ hA) z := by
  have h := (hJ.fst.comp x.1 (hasFDerivAt_prodMk_left (𝕜 := ℂ) x.1 x.2)).fderiv
  exact DFunLike.congr_fun h z

/-- Formula for the Čech representative of the tangent sequence at a point
of the overlap, for an actual nonlinear differentiable change of charts.
Neither the formula for the vertical inverse nor the mixed partial derivative
is supplied as a hypothesis. -/
theorem fderiv_horizontal_difference
    (hJ : HasFDerivAt (fun p : V × S => (φ p, ψ p.2)) J.toContinuousLinearMap x)
    (hA : HasFDerivAt ψ A.toContinuousLinearMap x.2) (v : S) :
    J.symm (0, A v) - (0, v) =
      (-((verticalEquiv J A (base_block hJ hA)).symm
        (fderiv ℂ (fun s => φ (x.1, s)) x.2 v)), 0) := by
  have h := (hJ.fst.comp x.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) x.1 x.2)).fderiv
  have mixed : fderiv ℂ (fun s => φ (x.1, s)) x.2 v = (J (0, v)).1 :=
    DFunLike.congr_fun h v
  rw [mixed]
  exact horizontal_difference J A (base_block hJ hA) v

/-- The overlap tensor in old coordinates, computed by applying the derivative
of the inverse chart to the new horizontal lift of the base differential,
then projecting to the old vertical factor. The vertical projection of the
old horizontal lift is zero. -/
noncomputable def overlapTensor (chart : V × S → W × T) (inverse : W × T → V × S)
    (baseChange : S → T) (p : V × S) : S →L[ℂ] V :=
  ((ContinuousLinearMap.fst ℂ V S).comp (fderiv ℂ inverse (chart p))).comp
    ((ContinuousLinearMap.inr ℂ W T).comp (fderiv ℂ baseChange p.2))

/-- The derivative used for the inverse chart follows from the local inverse
identity and differentiability. In particular the inverse-Jacobian formula
does not require the global chart maps to be inverse on all model spaces. -/
theorem inverse_chart_derivative {chart : V × S → W × T} {inverse : W × T → V × S}
    (hJ : HasFDerivAt chart J.toContinuousLinearMap x)
    (hinv : DifferentiableAt ℂ inverse (chart x))
    (hinverse : inverse ∘ chart =ᶠ[nhds x] id) :
    HasFDerivAt inverse J.symm.toContinuousLinearMap (chart x) := by
  have hcomp := hinv.hasFDerivAt.comp x hJ
  have heq := hcomp.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hinverse)
  have lid : fderiv ℂ inverse (chart x) = J.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    have h := DFunLike.congr_fun heq (J.symm y)
    change fderiv ℂ inverse (chart x) (J (J.symm y)) = J.symm y at h
    simpa using h
  exact lid ▸ hinv.hasFDerivAt

/-- For inverse coordinate maps this tensor is the Čech formula −B⁻¹C. -/
theorem overlapTensor_eq_negative_mixed_partial {inverse : W × T → V × S}
    (hJ : HasFDerivAt (fun p : V × S => (φ p, ψ p.2)) J.toContinuousLinearMap x)
    (hA : HasFDerivAt ψ A.toContinuousLinearMap x.2)
    (hInv : HasFDerivAt inverse J.symm.toContinuousLinearMap (φ x, ψ x.2)) (v : S) :
    overlapTensor (fun p : V × S => (φ p, ψ p.2)) inverse ψ x v =
      -((verticalEquiv J A (base_block hJ hA)).symm
        (fderiv ℂ (fun s => φ (x.1, s)) x.2 v)) := by
  have h := congrArg Prod.fst (fderiv_horizontal_difference hJ hA v)
  simpa [overlapTensor, hInv.fderiv, hA.fderiv] using h

/-- Holomorphicity of the Čech representative in adapted charts. It suffices
that the chart be differentiable and that the inverse and the base change
have two complex derivatives near the point; these local hypotheses hold for
holomorphic transition maps of complex manifolds. -/
theorem overlapTensor_differentiableAt (chart : V × S → W × T) (inverse : W × T → V × S)
    (baseChange : S → T) (p : V × S) (hc : DifferentiableAt ℂ chart p)
    (hi : ContDiffAt ℂ 2 inverse (chart p)) (ha : ContDiffAt ℂ 2 baseChange p.2) :
    DifferentiableAt ℂ (overlapTensor chart inverse baseChange) p := by
  have hInv : DifferentiableAt ℂ (fun y => fderiv ℂ inverse (chart y)) p :=
    ((hi.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).comp p hc
  have hBase : DifferentiableAt ℂ (fun y : V × S => fderiv ℂ baseChange y.2) p :=
    ((ha.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).comp p differentiableAt_snd
  exact ((differentiableAt_const (ContinuousLinearMap.fst ℂ V S)).clm_comp hInv).clm_comp
    ((differentiableAt_const (ContinuousLinearMap.inr ℂ W T)).clm_comp hBase)

end NonlinearHodge.PaperGeometry.AdaptedJacobian
