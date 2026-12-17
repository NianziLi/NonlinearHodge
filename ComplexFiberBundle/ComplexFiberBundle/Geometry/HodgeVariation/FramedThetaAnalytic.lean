import ComplexFiberBundle.Geometry.HodgeVariation.AdjointFrameHolomorphic
import ComplexFiberBundle.Geometry.HodgeVariation.GroupStart

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
open Common LocalDolbeault
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} {S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    {D : Type} [TopologicalSpace D] {Δ : Type*} [SMul Δ D]

private theorem shift_dbar {d : ℕ} {T : ℂ → Coord d} {x : ℂ}
    (h : DifferentiableAt ℝ T x) :
    dbar T x 1 = delta false (fun w => T (x+w)) 0 1 := by
  have hd : HasFDerivAt (fun w : ℂ => x+w) (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id _).const_add _
  have ht : HasFDerivAt T (fderiv ℝ T x) (x+0) := by rw [add_zero]; exact h.hasFDerivAt
  have he : fderiv ℝ (fun w => T (x+w)) 0 = fderiv ℝ T x := (ht.comp 0 hd).fderiv
  unfold delta
  rw [he]
  rfl

theorem theta_smooth {d : ℕ} {A : ℂ → ℂ →L[ℝ] Coord d} {x : ℂ}
    (h : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun z => coeff10 (A (z+0) 1) (A (z+0) (Complex.I • (1:ℂ)))) x := by
  simp only [add_zero,coeff10]
  have h1 : ContDiffAt ℝ ∞ (fun _ : ℂ => (2:ℂ)⁻¹) x := contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun _ : ℂ => Complex.I) x := contDiffAt_const
  exact h1.smul ((h.clm_apply contDiffAt_const).sub
    (h2.smul (h.clm_apply contDiffAt_const)))

/-- The adjoint coefficient of the actual horizontal Higgs field in
any holomorphic frame is analytic. -/
theorem framed_theta_analytic (L : LieCharts G) (ss : SemisimpleGroup G)
    {f : X → S} (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) (s : S) :
    let B := curveManifold A genus s
    let Y := L.manifold
    letI := B.charted
    letI := L.charts
    letI : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
    letI : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
    ∀ {π : D → B.carrier} {M : Δ → G} {u : Field B Y D}, IsHiggsField B Y π M u →
      ∀ (p : B.carrier) (x : B.model), x ∈ (chartAt B.model p).target →
        ∀ τ, Siu.LiftGerm π p x τ →
          let β := fun z : ℂ => bar B Y (u p τ) z (1 : ℂ) 0
          let T := fun z : ℂ => theta B Y (u p τ) z (1 : ℂ) 0
          ∀ g : ℂ → G, (∀ᶠ z in 𝓝 x, L.BarFrameAt β g z) →
            AnalyticAt ℂ (fun z => localAd Y (g z)⁻¹ (T z)) x := by
  intro B Y
  let := B.charted
  let := L.charts
  let : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  let : IsScalarTower ℝ ℂ Y.model := inferInstanceAs (IsScalarTower ℝ ℂ (Coord L.dim))
  have := L.countable
  obtain ⟨i,hG,_⟩ := L.groupStart ss
  let := i
  intro π M u hu p x hx τ hτ β T g hg
  have hol : ∀ᶠ w in 𝓝 x, DifferentiableAt ℂ (fun z : ℂ => localAd Y (g z)⁻¹ (T z)) w := by
    filter_upwards [hg,hτ.eventually_nhds,(chartAt B.model p).open_target.mem_nhds hx] with w hgw ht hw
    have h := (hu.1 p w hw).2 τ ht
    have hc : DifferentiableAt ℝ T w := (theta_smooth (A := u p τ) h.1).differentiableAt (by simp)
    apply adjoint_frame_holomorphic Y hG hgw.1 (hgw.2.1.differentiableAt (by simp)) hgw.2.2 hc
    have he : (fun z : ℂ => T (w+z)) = theta B Y (u p τ) w (1 : ℂ) := by
      funext z
      change coeff10 (u p τ (w+z+0) 1) (u p τ (w+z+0) (Complex.I • (1:ℂ))) = _
      rw [add_zero]
      rfl
    rw [shift_dbar hc,he]
    exact neg_eq_zero.mp (h.2.2.1 (1 : ℂ) (1 : ℂ))
  obtain ⟨V,hV,ho,hm⟩ := _root_.mem_nhds_iff.mp hol
  exact (show DifferentiableOn ℂ (fun z : ℂ => localAd Y (g z)⁻¹ (T z)) V from
    fun w hw => (show DifferentiableAt ℂ _ w from hV hw).differentiableWithinAt).analyticAt
      (ho.mem_nhds hm)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
