import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuGlobalThreeForm
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuGlobalVanishing

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Frobenius ComplexOrder
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

attribute [local instance] Submersion.underlyingRealManifold
universe u
variable {n : ℕ} {S : ComplexManifold.{u}}
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    {om : S.carrier → Bil S.model}
    {D₀ Γ : Type*} [TopologicalSpace D₀] [SMul Γ D₀] [ContinuousConstSMul Γ D₀]
    {π : D₀ → S.carrier}
local instance coveringMatrixTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance coveringMatrixModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule


/-- From the real Siu vanishing condition to the harmonic trace in a
second Kähler metric on the same base. -/
theorem kahler_trace_of_vanishing
    (hom : IsKahler om) (p : S.carrier) {x : S.model}
    (hx : x ∈ (chartAt S.model p).target) (B : S.model → S.model →L[ℝ] HMat n)
    (hv : ∀ u v, Vanishing ((Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ) B x u v) :
    let g := metricInChart (LiftedSource.metric (S:=S) id om) p
    ∀ e : Fin (Module.finrank ℝ S.model) → S.model, SpatialFrame g x e →
      (∑ i, (fderiv ℝ B x (e i) (e i) - B x (metricChristoffel g x (e i) (e i)))) = 0 := by
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  intro g e he
  have hj (u : S.model) : ((Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ) (((Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ) u) = -u := by
    change Complex.I • Complex.I • u = -u
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  have hs (u v : S.model) : g x u v = g x v u :=
    (LiftedSource.base_smooth (S := S) hom).1 _ _ _
  exact trace_of_vanishing ((Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ) hj hs (J_orthogonal (S := S) hom p hx)
    (metricChristoffel g x) (metricChristoffel_JJ (S:=S) hom p hx) B hv he

/-- A matrix metric equivariant up to constant congruence on a covering
of a compact Kähler manifold is pluriharmonic if it is harmonic in every
sheet. In particular the same matrix field is harmonic for any other
Kähler metric on the base, in every local lift. -/
theorem coveringSiu [CompactSpace S.carrier]
    (hom : IsKahler om)
    (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hπ : ∀ γ : Γ, ∀ d, π (γ • d) = π d)
    (htrans : ∀ a b : D₀, π b = π a → ∃! γ : Γ, γ • a = b)
    (H R : D₀ → HMat n)
    (hframe : ∀ γ : Γ, ∃ A Q : HMat n, A * Q = 1 ∧ ∀ d, H (γ • d) = Aᴴ * H d * A)
    (hi : ∀ d, H d * R d = 1) (hpos : ∀ d, (H d).PosDef)
    (hlocal : ∀ (p : S.carrier) (x : S.model), x ∈ (chartAt S.model p).target →
      ∀ τ : S.model → D₀, LiftGerm π p x τ →
      let g := metricInChart (LiftedSource.metric (S := S) id om) p
      let B := reductionForm (H ∘ τ) (R ∘ τ)
      ContDiffAt ℝ ∞ (H ∘ τ) x ∧ ContDiffAt ℝ ∞ (R ∘ τ) x ∧
      ∀ e : Fin (Module.finrank ℝ S.model) → S.model, SpatialFrame g x e →
        (∑ i, (fderiv ℝ B x (e i) (e i) - B x (metricChristoffel g x (e i) (e i)))) = 0) :
    ∀ (p : S.carrier) (x : S.model), x ∈ (chartAt S.model p).target →
    ∀ τ : S.model → D₀, LiftGerm π p x τ →
    let B := reductionForm (H ∘ τ) (R ∘ τ)
    (∀ u v, Vanishing ((Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ) B x u v) ∧
    ∀ om' : S.carrier → Bil S.model, IsKahler om' →
      let g := metricInChart (LiftedSource.metric (S:=S) id om') p
      ∀ e : Fin (Module.finrank ℝ S.model) → S.model, SpatialFrame g x e →
        (∑ i, (fderiv ℝ B x (e i) (e i) - B x (metricChristoffel g x (e i) (e i)))) = 0 := by
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  obtain ⟨C₀,hC⟩ := globalThreeForm ((Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ) (fun _ => rfl) hc hs hπ htrans H R hframe hi
    (fun p x hx τ ht =>
      ⟨(hlocal p x hx τ ht).1,(hlocal p x hx τ ht).2.1⟩)
  have hred (p : S.carrier) (x : S.model) (hx : x ∈ (chartAt S.model p).target)
      (τ : S.model → D₀) (ht : LiftGerm π p x τ) :
      LocalReduction (S:=S) om ((Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ) C₀ p x (H ∘ τ) (R ∘ τ) := by
    obtain ⟨hH,hR,htr⟩ := hlocal p x hx τ ht
    exact ⟨hH,hR,Eventually.of_forall fun _ => hi _,
      Eventually.of_forall fun _ => hpos _,htr,hC p x hx τ ht⟩
  have hw (p : S.carrier) (x : S.model) (hx : x ∈ (chartAt S.model p).target) :
      ∃ H' R' : S.model → HMat n, LocalReduction (S:=S) om ((Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ) C₀ p x H' R' := by
    obtain ⟨τ,ht⟩ := existsLiftGerm hc hs p hx
    exact ⟨H ∘ τ,R ∘ τ,hred p x hx τ ht⟩
  intro p x hx τ ht B
  have h := matrixSiuGlobal (S:=S) (n:=n) hom C₀ hw p x hx _ _ (hred p x hx τ ht)
  exact ⟨h,fun _ h' => kahler_trace_of_vanishing (S:=S) h' p hx B h⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
