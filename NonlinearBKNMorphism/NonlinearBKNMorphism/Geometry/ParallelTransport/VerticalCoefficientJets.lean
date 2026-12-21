import NonlinearBKNMorphism.Geometry.ParallelTransport.SmoothedBeltramiCurl

/-! # First derivatives in real coordinates via vertical columns -/

noncomputable section
open Complex Set Metric Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {A : Field n m} {x : TotalModel n m} {M : ℝ}

section First

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {y : E}

theorem jet_one : JetAt 1 M f y ↔ ‖f y‖ ≤ M ∧ ‖fderiv ℝ f y‖ ≤ M := by
  constructor
  · intro h
    exact ⟨by simpa only [norm_iteratedFDeriv_zero] using h 0 (by decide),
      by simpa only [norm_iteratedFDeriv_one] using h 1 le_rfl⟩
  · rintro ⟨h₀,h₁⟩ j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [norm_iteratedFDeriv_zero]; exact h₀
    · rw [norm_iteratedFDeriv_one]; exact h₁

theorem JetAt.congr {k : ℕ} (h : JetAt k M f y) (e : f =ᶠ[𝓝 y] g) : JetAt k M g y := by
  intro j hj
  rw [← (e.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h j hj

theorem JetAt.add {N : ℝ} (ha : JetAt 1 M f y) (hb : JetAt 1 N g y)
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    JetAt 1 (M+N) (f+g) y := by
  rw [jet_one] at ha hb ⊢
  rw [Pi.add_apply,fderiv_add hf hg]
  exact ⟨(norm_add_le _ _).trans (add_le_add ha.1 hb.1),
    (norm_add_le _ _).trans (add_le_add ha.2 hb.2)⟩

end First

def col (A : Field n m) (w : Coord m) (x : TotalModel n m) := A x w

theorem d_col (ha : DifferentiableAt ℝ A x) (w : Coord m) :
    HasFDerivAt (col A w) ((fderiv ℝ A x).flip w) x := by
  have h := ha.hasFDerivAt.clm_apply (hasFDerivAt_const w x (𝕜 := ℝ))
  simp only [ContinuousLinearMap.comp_zero,zero_add] at h
  exact h

theorem jet_col (ha : DifferentiableAt ℝ A x) (hb : JetAt 1 M A x)
    (i : Fin m) : JetAt 1 M (col A (axis i)) x := by
  rw [jet_one] at hb ⊢
  refine ⟨((A x).le_opNorm_of_le (axis_norm i)).trans ?_,?_⟩
  · simpa using hb.1
  rw [(d_col ha _).fderiv]
  refine ((fderiv ℝ A x).flip.le_opNorm_of_le (axis_norm i)).trans ?_
  simpa using hb.2

theorem d_antilinear (ha : DifferentiableAt ℝ A x)
    (he : ∀ᶠ y in 𝓝 x, ∀ v, A y (I • v) = -(I • A y v))
    (w : TotalModel n m) (v : Coord m) :
    fderiv ℝ A x w (I • v) = -(I • fderiv ℝ A x w v) := by
  have d := ((d_col ha v).const_smul I).neg
  have eq : col A (I • v) =ᶠ[𝓝 x] fun y => -(I • col A v y) := he.mono fun _ h => h v
  have hh := (d_col ha (I • v)).unique (d.congr_of_eventuallyEq eq)
  exact congrArg (fun B : TotalModel n m →L[ℝ] Coord m => B w) hh

theorem jet_of_cols (ha : DifferentiableAt ℝ A x)
    (he : ∀ᶠ y in 𝓝 x, ∀ v, A y (I • v) = -(I • A y v))
    (hM : 0 ≤ M) (hb : ∀ i, JetAt 1 M (col A (axis i)) x) :
    JetAt 1 (m*M) A x := by
  rw [jet_one]
  refine ⟨anti_bound (he.self_of_nhds) hM fun i => (jet_one.mp (hb i)).1,?_⟩
  refine (fderiv ℝ A x).opNorm_le_bound (by positivity) ?_
  intro w
  rw [mul_assoc]
  refine anti_bound (d_antilinear ha he w) (by positivity) ?_
  intro i
  have h := (jet_one.mp (hb i)).2
  rw [(d_col ha _).fderiv] at h
  exact (((fderiv ℝ A x).flip (axis i)).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

def preError (A : Field n m) (u : TotalModel n m → Coord m) (x : TotalModel n m) :=
  A x - antiPart (standard m) (verticalD u x)

theorem preError_diff (ha : DifferentiableAt ℝ A x) {u : TotalModel n m → Coord m}
    (hu : ContDiff ℝ ∞ u) : DifferentiableAt ℝ (preError A u) x := by
  have hd : ContDiff ℝ ∞ (verticalD u) :=
    (contDiff_infty_iff_fderiv.mp hu).2.clm_comp contDiff_const
  have hz : ContDiff ℝ ∞ (fun _ : TotalModel n m => standard m) := contDiff_const
  have hz' : ContDiff ℝ ∞ (fun _ : TotalModel n m => (2:ℝ)⁻¹) := contDiff_const
  have hw : ContDiff ℝ ∞ (fun y => antiPart (standard m) (verticalD u y)) :=
    hz'.smul (hd.add (hz.clm_comp (hd.clm_comp hz)))
  exact ha.sub (hw.differentiable (by simp) x)

theorem preError_jet {B : Field n m} {u : TotalModel n m → Coord m}
    {v : Fin m → TotalModel n m → Coord m} {r b N : ℝ} {C : ℕ → ℝ}
    (hv : VectorApprox C r b B u v) (hx : ‖x‖ < r)
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x)
    (he : ∀ᶠ y in 𝓝 x, ∀ w, A y (I • w) = -(I • A y w))
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hA : JetAt 1 M (A-B) x)
    (hV : ∀ i, JetAt 1 N (v i) x) :
    JetAt 1 (m * (M + N)) (preError A u) x := by
  refine jet_of_cols (preError_diff ha hv.smooth) ?_ (add_nonneg hM hN) ?_
  · filter_upwards [he] with y hy w
    rw [preError,sub_apply,hy,anti_standard,sub_apply,smul_sub]
    abel
  · intro i
    have hd : DifferentiableAt ℝ (A-B) x := ha.sub hb
    have g := jet_col hd hA i
    have hm := g.add (hV i) (d_col hd _).differentiableAt
      ((hv.smoothError i).differentiable (by simp) x)
    apply hm.congr
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    rw [Pi.add_apply,← hv.identity y (le_of_lt hy),col,col,Pi.sub_apply,sub_apply,
      sub_apply,preError,sub_apply]
    abel


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
