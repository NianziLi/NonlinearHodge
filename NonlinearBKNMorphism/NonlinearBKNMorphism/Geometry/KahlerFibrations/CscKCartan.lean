import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKRealCoordinates

noncomputable section
open Filter Set
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {U : Set (Coord n)} {x : Coord n}
    {A : Coord n → Bilinear n} {W : Coord n → Coord n} {f : Coord n → ℝ}

private lemma dFixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Coord n → Coord n →L[ℝ] F} (hg : DifferentiableAt ℝ g x)
    (v a : Coord n) : fderiv ℝ (fun z => g z a) x v = fderiv ℝ g x v a := by
  have hd := hg.hasFDerivAt.clm_apply (hasFDerivAt_const a x (𝕜 := ℝ))
  rw [hd.fderiv]
  simp

private lemma altD (hU : IsOpen U) (hx : x ∈ U) (hA : DifferentiableAt ℝ A x)
    (halt : ∀ z ∈ U, ∀ v, A z v v = 0) (v w : Coord n) : fderiv ℝ A x v w w = 0 := by
  have he : (fun z => A z w w) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact halt z hz w
  have h' : DifferentiableAt ℝ (fun z => A z w) x := hA.clm_apply (differentiableAt_const w)
  rw [← dFixed hA v w,← dFixed h' v w,he.fderiv_eq,fderiv_const_apply]
  rfl

/-- Cartan's formula in a fixed real chart, for a closed two-form. -/
theorem cartan (hU : IsOpen U) (hx : x ∈ U) (hA : DifferentiableAt ℝ A x)
    (halt : ∀ z ∈ U, ∀ v, A z v v = 0)
    (hclosed : ∀ a b c, fderiv ℝ A x a b c + fderiv ℝ A x b c a + fderiv ℝ A x c a b = 0)
    (hW : DifferentiableAt ℝ W x) (v w : Coord n) :
    localExterior (fun z => A z (W z)) x v w =
      fderiv ℝ A x (W x) v w + A x (fderiv ℝ W x v) w + A x v (fderiv ℝ W x w) := by
  have hd (a b : Coord n) :
      fderiv ℝ (fun z => A z (W z)) x a b =
        fderiv ℝ A x a (W x) b + A x (fderiv ℝ W x a) b := by
    rw [(hA.hasFDerivAt.clm_apply hW.hasFDerivAt).fderiv]
    simp [add_comm]
  rw [localExterior,altJet_apply,hd,hd]
  linarith only [hclosed (W x) v w, skew_alt (altD hU hx hA halt v) (W x) w,
    skew_alt (halt x hx) (fderiv ℝ W x w) v]

theorem cartan_kahler (hU : IsOpen U) (hx : x ∈ U)
    (hA : LocalKahler U A) (hW : DifferentiableAt ℝ W x) (v w : Coord n) :
    localExterior (fun z => A z (W z)) x v w =
      fderiv ℝ A x (W x) v w + A x (fderiv ℝ W x v) w + A x v (fderiv ℝ W x w) := by
  exact cartan hU hx ((hA.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    (fun z hz => (hA.2.2 z hz).1) (hA.2.2 x hx).2.2.2 hW v w

/-- The curvature is obtained by a fixed real-linear map applied to the Hessian. -/
private def curvatureMap (n : ℕ) : Bilinear n →L[ℝ] Bilinear n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B : Bilinear n =>
        (2:ℝ)⁻¹ • (B.flip.comp (J n) - (B.flip.comp (J n)).flip)
      map_add' := by
        intro B C
        ext u v
        simp only [smul_apply,sub_apply,
          ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
          add_apply,smul_eq_mul]
        ring
      map_smul' := by
        intro c B
        ext u v
        simp only [smul_apply,sub_apply,
          ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
          RingHom.id_apply,smul_eq_mul]
        ring }

theorem curv_smooth (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (curv f) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := hd.fderiv_right (by simp)
  have hL : ContDiff ℝ ∞ (curvatureMap n) :=
    ContinuousLinearMap.contDiff (E := Bilinear n) (F := Bilinear n) _
  exact hL.contDiffAt.comp x h2

private lemma curvD (hf : ContDiffAt ℝ ∞ f x) (a v w : Coord n) :
    fderiv ℝ (curv f) x a v w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a v (Complex.I • w)) / 2 := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := hd.fderiv_right (by simp)
  have hL : HasFDerivAt (curvatureMap n) (curvatureMap n) (fderiv ℝ (fderiv ℝ f) x) :=
    ContinuousLinearMap.hasFDerivAt (E := Bilinear n) (F := Bilinear n) _
  have h3 := hL.comp x
    (h2.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ ((curvatureMap n) ∘ fderiv ℝ (fderiv ℝ f)) x a v w = _
  rw [h3.fderiv,ContinuousLinearMap.comp_apply]
  rw [div_eq_inv_mul]
  rfl

theorem curv_closed (hf : ContDiffAt ℝ ∞ f x) (a b c : Coord n) :
    fderiv ℝ (curv f) x a b c + fderiv ℝ (curv f) x b c a +
      fderiv ℝ (curv f) x c a b = 0 := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hs := hd.isSymmSndFDerivAt (by simp)
  rw [curvD hf,curvD hf,curvD hf,hs c a,hs b a,hs c b]
  ring

theorem cartan_curv (hf : ContDiffAt ℝ ∞ f x) (hW : DifferentiableAt ℝ W x)
    (v w : Coord n) :
    localExterior (fun z => curv f z (W z)) x v w =
      fderiv ℝ (curv f) x (W x) v w + curv f x (fderiv ℝ W x v) w +
        curv f x v (fderiv ℝ W x w) := by
  apply cartan isOpen_univ (mem_univ x) ((curv_smooth hf).differentiableAt (by simp))
    _ (curv_closed hf) hW
  intro z _ a
  rw [curv_apply,sub_self,zero_div]

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
