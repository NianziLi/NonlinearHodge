import ComplexFiberBundle.Geometry.HodgeVariation.SmallGaugeJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open CompactJet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : ℂ → V} {x : ℂ}

private theorem analytic_jet (hf : AnalyticAt ℂ f x) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) x := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- The real directional derivatives used in the measured chart can be
computed from the ordinary holomorphic derivatives of every coordinate. -/
theorem spatial_holomorphic (hf : AnalyticAt ℂ f x) (ℓ : V →L[ℂ] ℂ) (v : List ℂ) :
    spatial v (ℓ ∘ f) x = v.prod * ℓ (iteratedDeriv v.length f x) := by
  induction v generalizing x with
  | nil => simp [spatial]
  | cons u v ih =>
    let A : V →L[ℂ] ℂ := v.prod • ℓ
    let g := iteratedDeriv v.length f
    have he : spatial v (ℓ ∘ f) =ᶠ[𝓝 x] A ∘ g :=
      hf.eventually_analyticAt.mono fun _ hy => ih hy
    have hd : DifferentiableAt ℂ g x := (analytic_jet hf _).differentiableAt
    have hu : fderiv ℂ g x u = u • deriv g x := by
      calc
        _ = fderiv ℂ g x (u • (1:ℂ)) := by simp
        _ = _ := by rw [map_smul,fderiv_apply_one_eq_deriv]
    dsimp only [spatial]
    rw [he.fderiv_eq,((A.hasFDerivAt.comp x hd.hasFDerivAt).restrictScalars ℝ).fderiv]
    change A (fderiv ℂ g x u) = _
    rw [hu,List.prod_cons,List.length_cons,iteratedDeriv_succ,map_smul]
    simp [A,g,smul_eq_mul,mul_assoc]

variable {ι : Type*} {l : Filter ι} {K : Set ℂ} {F : ι → ℂ → V}

theorem spatial_difference_limit (ℓ : V →L[ℂ] ℂ) (v : List ℂ)
    (hf : ∀ z ∈ K, AnalyticAt ℂ f z)
    (hF : ∀ᶠ m in l, ∀ z ∈ K, AnalyticAt ℂ (F m) z)
    (hd : TendstoUniformlyOn (fun m => iteratedDeriv v.length (F m))
      (iteratedDeriv v.length f) l K) :
    TendstoUniformlyOn (fun m => spatial v (ℓ ∘ (F m - f))) (fun _ => 0) l K := by
  let A : V →L[ℂ] ℂ := v.prod • ℓ
  have hlim := A.uniformContinuous.comp_tendstoUniformlyOn hd
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [hF,Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with m hm h
  intro z hz
  have hsub : iteratedDeriv v.length (F m - f) z =
      iteratedDeriv v.length (F m) z - iteratedDeriv v.length f z :=
    iteratedDeriv_sub (hm z hz).contDiffAt (hf z hz).contDiffAt
  rw [spatial_holomorphic ((hm z hz).sub (hf z hz)),hsub,dist_zero_left]
  change ‖A (iteratedDeriv v.length (F m) z - iteratedDeriv v.length f z)‖ < ε
  rw [map_sub,← dist_eq_norm,dist_comm]
  exact h z hz

theorem spatial_local_limit (ℓ : V →L[ℂ] ℂ) {n : ℕ} {D : Set ℂ}
    (hD : IsOpen D) (hK : IsCompact K) (hs : K ⊆ D)
    (hf : ∀ z ∈ K, AnalyticAt ℂ f z)
    (hF : ∀ᶠ m in l, ∀ z ∈ K, AnalyticAt ℂ (F m) z)
    (hd : ∀ k : ℕ, k ≤ n → TendstoLocallyUniformlyOn (fun m => iteratedDeriv k (F m))
      (iteratedDeriv k f) l D) (r : Index n) :
    TendstoUniformlyOn (fun m => spatial (dirs r) (ℓ ∘ (F m - f))) (fun _ => 0) l K := by
  apply spatial_difference_limit ℓ _ hf hF
  have hn : (dirs r).length ≤ n := by
    simp only [dirs,List.length_ofFn]
    exact Nat.lt_succ_iff.mp r.1.isLt
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp (hd _ hn) K hs hK

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
