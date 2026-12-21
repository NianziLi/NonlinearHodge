import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMetricFlow

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]

/-- In the graph coordinates of a varying fibre map P, the lower order
terms depend only on position, fibre value and first spatial derivative.
L is the inverse of the vertical differential of P at this point. -/
def composeCorrection (P : E × F → F) (L : F →L[ℝ] F)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (Λ : F → F →L[ℝ] F →L[ℝ] F)
    (c : ι → E) (x : E) (w : F) (A : E →L[ℝ] F) : F :=
  L (∑ i, (fderiv ℝ (fderiv ℝ P) (x,w) (c i,A (c i)) (c i,A (c i)) +
    Λ (P (x,w)) (fderiv ℝ P (x,w) (c i,A (c i))) (fderiv ℝ P (x,w) (c i,A (c i))) -
    fderiv ℝ P (x,w) (Γ x (c i) (c i), A (Γ x (c i) (c i)))))

/-- Smooth variation with position, fibre coordinate, and spatial jet.
Only the values and derivatives at the indicated points are needed. -/
theorem composeCorrection_smooth
    {P : E × F → F} {L : E × F → F →L[ℝ] F}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {Λ : F → F →L[ℝ] F →L[ℝ] F}
    {c : E → ι → E} {x : E} {w : F} (A : E →L[ℝ] F)
    (hP : ContDiffAt ℝ ∞ P (x,w)) (hL : ContDiffAt ℝ ∞ L (x,w))
    (hΓ : ContDiffAt ℝ ∞ Γ x) (hΛ : ContDiffAt ℝ ∞ Λ (P (x,w)))
    (hc : ∀ i, ContDiffAt ℝ ∞ (fun y => c y i) x) :
    ContDiffAt ℝ ∞ (fun p : E × F × (E →L[ℝ] F) =>
      composeCorrection P (L (p.1,p.2.1)) Γ Λ (c p.1) p.1 p.2.1 p.2.2) (x,w,A) := by
  let q := (x,w,A)
  let z : E × F × (E →L[ℝ] F) → E × F := fun p => (p.1,p.2.1)
  have hz : ContDiffAt ℝ ∞ z q := contDiffAt_fst.prodMk contDiffAt_snd.fst
  have ha : ContDiffAt ℝ ∞ (fun p : E × F × (E →L[ℝ] F) => p.2.2) q :=
    contDiffAt_snd.snd
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ P) (x,w) := hP.fderiv_right (by simp)
  have hD₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ P)) (x,w) :=
    hD.fderiv_right (by simp)
  have hΛ' := (hΛ.comp _ hP).comp q hz
  unfold composeCorrection
  refine (hL.comp q hz).clm_apply (ContDiffAt.sum ?_)
  intro i _
  have hi := (hc i).comp q contDiffAt_fst
  have hj := hi.prodMk (ha.clm_apply hi)
  have hd := (hD.comp q hz).clm_apply hj
  have hg := ((hΓ.comp q contDiffAt_fst).clm_apply hi).clm_apply hi
  exact ((((hD₂.comp q hz).clm_apply hj).clm_apply hj).add
    ((hΛ'.clm_apply hd).clm_apply hd)).sub
      ((hD.comp q hz).clm_apply (hg.prodMk (ha.clm_apply hg)))

private theorem diffNear {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h1 : ContDiffAt ℝ 1 f x := h.of_le (by simp)
  filter_upwards [h1.eventually (by simp)] with y hy using hy.differentiableAt (by simp)

private theorem secondComp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E}
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x) (a b : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x a b =
      fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x a b) +
      fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x a) (fderiv ℝ f x b) := by
  have he : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [diffNear hf, hf.continuousAt.eventually (diffNear hg)] with y fy gy
    exact fderiv_comp y gy fy
  have dg := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have df := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h := (dg.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt).clm_comp
    df.hasFDerivAt
  rw [he.fderiv_eq]
  exact congrArg (fun D : E →L[ℝ] E →L[ℝ] G => D a b) h.fderiv

private theorem sliceDeriv {f : E × ℝ → F} {x : E} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f (x,t)) (a : E) :
    fderiv ℝ (fun y => f (y,t)) x a = fderiv ℝ f (x,t) (a,0) := by
  have dj : HasFDerivAt (fun y => (y,t))
      ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact DFunLike.congr_fun ((hf.differentiableAt (by simp)).hasFDerivAt.comp x dj).fderiv a

private theorem sliceSecond {f : E × ℝ → F} {x : E} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f (x,t)) (a b : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (y,t))) x a b =
      fderiv ℝ (fderiv ℝ f) (x,t) (a,0) (b,0) := by
  let j := fun y : E => (y,t)
  let J := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)
  have dj (y : E) : HasFDerivAt j J y :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hj : ContDiffAt ℝ ∞ j x := contDiffAt_id.prodMk contDiffAt_const
  have hj₁ : fderiv ℝ j = fun _ => J := funext fun y => (dj y).fderiv
  have hj₂ : fderiv ℝ (fderiv ℝ j) x = 0 := by
    rw [hj₁]
    exact (hasFDerivAt_const _ _).fderiv
  have h := secondComp (f := j) hf hj a b
  rw [hj₂, hj₁, zero_apply, zero_apply, map_zero,
    zero_add] at h
  exact h

private theorem graphDeriv {k : E → F} {x : E} (hk : DifferentiableAt ℝ k x) (a : E) :
    fderiv ℝ (fun y => (y,k y)) x a = (a,fderiv ℝ k x a) := by
  exact DFunLike.congr_fun ((hasFDerivAt_id x).prodMk hk.hasFDerivAt).fderiv a

private theorem graphSecond {k : E → F} {x : E} (hk : ContDiffAt ℝ ∞ k x) (a b : E) :
    fderiv ℝ (fderiv ℝ (fun y => (y,k y))) x a b =
      (0,fderiv ℝ (fderiv ℝ k) x a b) := by
  let G := fun y => (y,k y)
  have hG : ContDiffAt ℝ ∞ G x := contDiffAt_id.prodMk hk
  have he : (fun y => fderiv ℝ G y b) =ᶠ[𝓝 x] (fun y => (b,fderiv ℝ k y b)) := by
    filter_upwards [diffNear hk] with y hy using graphDeriv hy b
  have dG := ((hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dk := ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dc : HasFDerivAt (fun _ => b) (0 : E →L[ℝ] E) x := hasFDerivAt_const _ _
  have dl := dG.clm_apply dc
  have dr := dc.prodMk (dk.clm_apply dc)
  have dh := DFunLike.congr_fun (dl.fderiv.symm.trans (he.fderiv_eq.trans dr.fderiv)) a
  simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, zero_apply] using dh

private theorem hessDecomposition {P : E × F → F} {L : F →L[ℝ] F}
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (Λ : F → F →L[ℝ] F →L[ℝ] F)
    {v : E × ℝ → F} {x : E} {t : ℝ}
    (hP : ContDiffAt ℝ ∞ P (x,v (x,t))) (hv : ContDiffAt ℝ ∞ v (x,t))
    (hl : ∀ w, L (fderiv ℝ P (x,v (x,t)) (0,w)) = w) (a : E) :
    let u := fun p : E × ℝ => P (p.1,v p)
    let k := fun y => v (y,t)
    let A := fderiv ℝ k x
    let z := (x,k x)
    L (covHess (productChristoffel Γ) Λ u (x,t) (a,0) (a,0)) =
      fderiv ℝ (fderiv ℝ k) x a a +
      L (fderiv ℝ (fderiv ℝ P) z (a,A a) (a,A a) +
        Λ (P z) (fderiv ℝ P z (a,A a)) (fderiv ℝ P z (a,A a)) -
        fderiv ℝ P z (Γ x a a, A (Γ x a a))) := by
  intro u k A z
  let G := fun y => (y,k y)
  have hu : ContDiffAt ℝ ∞ u (x,t) :=
    hP.comp (f := fun p : E × ℝ => (p.1,v p)) (x,t) (contDiffAt_fst.prodMk hv)
  have hk : ContDiffAt ℝ ∞ k x :=
    hv.comp (f := fun y => (y,t)) x (contDiffAt_id.prodMk contDiffAt_const)
  have hG : ContDiffAt ℝ ∞ G x := contDiffAt_id.prodMk hk
  have dg (b : E) : fderiv ℝ G x b = (b,A b) := graphDeriv (hk.differentiableAt (by simp)) b
  have du (b : E) : fderiv ℝ u (x,t) (b,0) = fderiv ℝ P z (b,A b) := by
    rw [← sliceDeriv hu]
    change fderiv ℝ (P ∘ G) x b = _
    rw [fderiv_comp x (hP.differentiableAt (by simp)) (hG.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, dg]
  have ddu : fderiv ℝ (fderiv ℝ u) (x,t) (a,0) (a,0) =
      fderiv ℝ P z (0,fderiv ℝ (fderiv ℝ k) x a a) +
      fderiv ℝ (fderiv ℝ P) z (a,A a) (a,A a) := by
    rw [← sliceSecond hu]
    change fderiv ℝ (fderiv ℝ (P ∘ G)) x a a = _
    rw [secondComp (f := G) hP hG, dg, graphSecond hk]
  unfold covHess
  rw [productChristoffel_apply, ddu, du, du, add_assoc, add_sub_assoc, map_add]
  rw [show L (fderiv ℝ P z (0,fderiv ℝ (fderiv ℝ k) x a a)) = _ from hl _]

/-- For a varying fibre chart with invertible vertical differential, the
geometric heat equation is equivalent to a semilinear parabolic system.
The spatial Hessian uses the time slice, while the geometric equation
uses the product connection on spacetime. -/
theorem composeCorrection_iff {P : E × F → F} {L : F →L[ℝ] F}
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (Λ : F → F →L[ℝ] F →L[ℝ] F)
    (c : ι → E) {v : E × ℝ → F} {x : E} {t : ℝ}
    (hP : ContDiffAt ℝ ∞ P (x,v (x,t))) (hv : ContDiffAt ℝ ∞ v (x,t))
    (hl : ∀ w, L (fderiv ℝ P (x,v (x,t)) (0,w)) = w)
    (hr : ∀ w, fderiv ℝ P (x,v (x,t)) (0,L w) = w) :
    HasDerivAt (fun τ => v (x,τ))
      ((∑ i, fderiv ℝ (fderiv ℝ (fun y => v (y,t))) x (c i) (c i)) +
        composeCorrection P L Γ Λ c x (v (x,t)) (fderiv ℝ (fun y => v (y,t)) x)) t ↔
    let u := fun p : E × ℝ => P (p.1,v p)
    fderiv ℝ u (x,t) (0,1) = ∑ i,
      covHess (productChristoffel Γ) Λ u (x,t) (c i,0) (c i,0) := by
  let u := fun p : E × ℝ => P (p.1,v p)
  have hL : Function.Injective L := by
    intro a b h
    exact (hr a).symm.trans ((congrArg (fun w => fderiv ℝ P (x,v (x,t)) (0,w)) h).trans (hr b))
  have dv := (hv.differentiableAt (by simp)).hasFDerivAt
  have htime : HasDerivAt (fun τ => v (x,τ)) (fderiv ℝ v (x,t) (0,1)) t :=
    dv.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  have du : fderiv ℝ u (x,t) (0,1) = fderiv ℝ P (x,v (x,t)) (0,fderiv ℝ v (x,t) (0,1)) := by
    have h := (hP.differentiableAt (by simp)).hasFDerivAt.comp (x,t)
      (hasFDerivAt_fst.prodMk dv)
    exact DFunLike.congr_fun h.fderiv (0,1)
  have hsum : L (∑ i, covHess (productChristoffel Γ) Λ u (x,t) (c i,0) (c i,0)) =
      (∑ i, fderiv ℝ (fderiv ℝ (fun y => v (y,t))) x (c i) (c i)) +
        composeCorrection P L Γ Λ c x (v (x,t)) (fderiv ℝ (fun y => v (y,t)) x) := by
    unfold composeCorrection
    rw [map_sum, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hessDecomposition Γ Λ hP hv hl (c i)
  change _ ↔ fderiv ℝ u (x,t) (0,1) =
    ∑ i, covHess (productChristoffel Γ) Λ u (x,t) (c i,0) (c i,0)
  rw [← hL.eq_iff, hsum, du, hl]
  exact ⟨fun hd => htime.unique hd, fun h => htime.congr_deriv h⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
