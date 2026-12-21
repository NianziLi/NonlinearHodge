import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuGlobalTrace
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuFormTensor
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuParallel

/-! Global Siu vanishing from local harmonic reductions.
The local fields need only agree through the invariant three-form.
Neither a preferred local lift nor a global matrix trivialization is required. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Frobenius ComplexOrder
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD transition)
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

attribute [local instance] Submersion.underlyingRealManifold

universe u
variable {n : ℕ} {S : ComplexManifold.{u}}
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  {om : S.carrier → Bil S.model}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local instance matrixTopologyGlobal : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace
local instance matrixModuleGlobal : Module ℝ Mat :=
  (inferInstance : NormedSpace ℝ Mat).toModule

/-- Harmonicity of a local positive Hermitian reduction, and its agreement
with the global trace form on a neighborhood of the test point. -/
def LocalReduction (om : S.carrier → Bil S.model) (J : S.model →L[ℝ] S.model)
    (C₀ : S.carrier → S.model → S.model → S.model → ℝ)
    (p : S.carrier) (x : S.model) (H R : S.model → HMat n) : Prop :=
  let G := metricInChart (metric (S:=S) id om) p
  let B := reductionForm H R
  ContDiffAt ℝ ∞ H x ∧ ContDiffAt ℝ ∞ R x ∧
  (∀ᶠ y in 𝓝 x, H y * R y = 1) ∧ (∀ᶠ y in 𝓝 x, (H y).PosDef) ∧
  (∀ e : Fin (Module.finrank ℝ S.model) → S.model, SpatialFrame G x e →
    (∑ i, (fderiv ℝ B x (e i) (e i) - B x (metricChristoffel G x (e i) (e i)))) = 0) ∧
  (∀ᶠ w in 𝓝 x, ∀ u v s, C₀ ((chartAt S.model p).symm w)
    (chartD p w u) (chartD p w v) (chartD p w s) = C J B w u v s)

local notation "J₀" => ContinuousLinearMap.restrictScalars ℝ (Complex.I • ContinuousLinearMap.id ℂ S.model)

theorem complex_sq (v : S.model) : J₀ (J₀ v) = -v := by
  change Complex.I • Complex.I • v = -v
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

omit [IsScalarTower ℝ ℂ S.model] in
private lemma chartD_at_id (p : S.carrier) (v : S.model) :
    chartD p (chartAt S.model p p) v = v := by
  let c := chartAt S.model p
  have hp := mem_chart_source S.model p
  change fderiv ℝ (transition p (c.symm (c p))) (c p) v = v
  rw [c.left_inv hp]
  have he : transition p p =ᶠ[𝓝 (c p)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with w hw
    exact c.right_inv hw
  rw [he.fderiv_eq,fderiv_id]
  rfl

variable {C₀ : S.carrier → S.model → S.model → S.model → ℝ}
  {p : S.carrier} {x : S.model} {H R : S.model → HMat n}

/-- The sign calculation uses the metric attached to ω. -/
theorem J_orthogonal (hom : IsKahler om) (p : S.carrier) {x : S.model}
    (hx : x ∈ (chartAt S.model p).target) (u v : S.model) :
    let G := metricInChart (metric (S:=S) id om) p
    G x (J₀ u) (J₀ v) = G x u v :=
  (kahler_parallel (S:=S) hom p x hx).1 u v

theorem metricChristoffel_JJ (hom : IsKahler om) (p : S.carrier) {x : S.model}
    (hx : x ∈ (chartAt S.model p).target) (u : S.model) :
    let G := metricInChart (metric (S:=S) id om) p
    metricChristoffel G x (J₀ u) (J₀ u) = -metricChristoffel G x u u := by
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  intro G
  let Γ := metricChristoffel G x
  have hp (a b : S.model) : Γ a (J₀ b) = J₀ (Γ a b) :=
    (kahler_parallel (S:=S) hom p x hx).2 a b
  have ht (a b : S.model) : Γ a b = Γ b a :=
    (sourceOfMetric (base_smooth (S:=S) hom) p).ht x hx a b
  change Γ (J₀ u) (J₀ u) = -Γ u u
  rw [hp,ht (J₀ u),hp,complex_sq (S:=S)]

private lemma local_sign (hom : IsKahler om) (hx : x ∈ (chartAt S.model p).target)
    (h : LocalReduction (S:=S) om J₀ C₀ p x H R)
    {e : Fin (Module.finrank ℝ S.model) → S.model}
    (he : SpatialFrame (metricInChart (metric (S:=S) id om) p) x e) :
    let B := reductionForm H R
    let Q := ∑ i, ∑ j, dC J₀ B x (e i) (J₀ (e i)) (e j) (J₀ (e j))
    Q ≤ 0 ∧ (Q = 0 → ∀ u v, Vanishing J₀ B x u v) := by
  let G := metricInChart (metric (S:=S) id om) p
  let Γ := metricChristoffel G x
  have hk := kahler_parallel (S:=S) hom p x hx
  have hΓ (u : S.model) : Γ (J₀ u) (J₀ u) = -Γ u u :=
    metricChristoffel_JJ (S:=S) hom p hx u
  obtain ⟨hH,hR,hHR,hpos,ht',_⟩ := h
  exact matrixSiuLocalSign J₀ (complex_sq (S:=S)) hk.1 (fun u v => Γ u v)
    hΓ hH hR hHR hpos ht' he

private def chartThree (C₀ : S.carrier → S.model → S.model → S.model → ℝ)
    (p : S.carrier) (x : S.model) : Three S.model := by
  classical
  let h := ∃ t : Three S.model, ∀ u v w, t u v w =
    C₀ ((chartAt S.model p).symm x) (chartD p x u) (chartD p x v) (chartD p x w)
  exact if ht : h then ht.choose else 0

private lemma chartThree_apply (h : LocalReduction (S:=S) om J₀ C₀ p x H R) (u v w : S.model) :
    chartThree (S:=S) C₀ p x u v w =
    C₀ ((chartAt S.model p).symm x) (chartD p x u) (chartD p x v) (chartD p x w) := by
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  have ht : ∃ t : Three S.model, ∀ a b c, t a b c =
      C₀ ((chartAt S.model p).symm x) (chartD p x a) (chartD p x b) (chartD p x c) :=
    ⟨traceTensor J₀ (reductionForm H R) x,fun a b c => (traceTensor_apply _ _ _ _ _ _).trans
      (h.2.2.2.2.2.self_of_nhds a b c).symm⟩
  unfold chartThree
  rw [dite_eq_left ht]
  exact ht.choose_spec u v w

/-- On a compact Kähler manifold, every local reduction giving the global
trace form has vanishing mixed curvature and Higgs commutator. -/
theorem matrixSiuGlobal [CompactSpace S.carrier]
    (hom : IsKahler om) (C₀ : S.carrier → S.model → S.model → S.model → ℝ)
    (hw : ∀ p : S.carrier, ∀ x ∈ (chartAt S.model p).target,
      ∃ H R : S.model → HMat n, LocalReduction (S:=S) om J₀ C₀ p x H R) :
    ∀ p : S.carrier, ∀ x ∈ (chartAt S.model p).target,
      ∀ H R : S.model → HMat n, LocalReduction (S:=S) om J₀ C₀ p x H R →
      ∀ u v, Vanishing J₀ (reductionForm H R) x u v := by
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  let g := metric (S:=S) id om
  have hg := base_smooth (S:=S) hom
  let c := chartThree (S:=S) C₀
  let T₀ := fun p : S.carrier => c p (chartAt S.model p p)
  have ce (p : S.carrier) (x : S.model) (hx : x ∈ (chartAt S.model p).target)
      (u v w : S.model) :
      c p x u v w = C₀ ((chartAt S.model p).symm x)
        (chartD p x u) (chartD p x v) (chartD p x w) := by
    obtain ⟨H,R,h⟩ := hw p x hx
    exact chartThree_apply h u v w
  have c0 (p : S.carrier) (u v w : S.model) : T₀ p u v w = C₀ p u v w := by
    have hp := mem_chart_source S.model p
    unfold T₀
    rw [ce p _ ((chartAt S.model p).map_source hp),(chartAt S.model p).left_inv hp,
      chartD_at_id (S:=S),chartD_at_id (S:=S),chartD_at_id (S:=S)]
  have cl {p : S.carrier} {x : S.model} (hx : x ∈ (chartAt S.model p).target)
      {H R : S.model → HMat n} (h : LocalReduction (S:=S) om J₀ C₀ p x H R) :
      ∀ᶠ y in 𝓝 x, ∀ u v w, c p y u v w = C J₀ (reductionForm H R) y u v w := by
    filter_upwards [(chartAt S.model p).open_target.mem_nhds hx,h.2.2.2.2.2] with y hy h' u v w
    exact (ce p y hy u v w).trans (h' u v w)
  have hsm (p : S.carrier) (x : S.model) (hx : x ∈ (chartAt S.model p).target) :
      ContDiffAt ℝ ∞ (c p) x := by
    obtain ⟨H,R,h⟩ := hw p x hx
    have hne : c p =ᶠ[𝓝 x] traceTensor J₀ (reductionForm H R) := by
      filter_upwards [cl hx h] with y hy
      ext u v w
      exact (hy u v w).trans (traceTensor_apply _ _ _ _ _ _).symm
    exact (traceTensor_smooth J₀ (reductionForm_smooth h.1 h.2.1)).congr_of_eventuallyEq hne
  have hcy (p : S.carrier) (x : S.model) (hx : x ∈ (chartAt S.model p).target) :
      ∀ u v w, c p x u v w = c p x v w u := by
    obtain ⟨H,R,h⟩ := hw p x hx
    intro u v w
    rw [(cl hx h).self_of_nhds,(cl hx h).self_of_nhds,C_cyclic _ _ _ u v w]
  have hs (p : S.carrier) (x : S.model) (hx : x ∈ (chartAt S.model p).target) :
      ∀ u v w, c p x u v w = -c p x u w v := by
    obtain ⟨H,R,h⟩ := hw p x hx
    intro u v w
    rw [(cl hx h).self_of_nhds,(cl hx h).self_of_nhds,C_flip _ _ _ u v w]
  have hn (p : S.carrier) (x : S.model) (hx : x ∈ (chartAt S.model p).target)
      (e : Fin (Module.finrank ℝ S.model) → S.model)
      (he : SpatialFrame (metricInChart g p) x e) :
      (∑ i, ∑ j, threeExterior (c p) x (e i) (J₀ (e i)) (e j) (J₀ (e j))) ≤ 0 := by
    obtain ⟨H,R,h⟩ := hw p x hx
    simp_rw [threeExterior_eq (cl hx h)]
    exact (local_sign hom hx h he).1
  have hzero := compact_three_trace hg (complex_sq (S:=S))
    (fun p _ hz => chartD_complex (S:=S) p hz)
    (kahler_parallel (S:=S) hom) T₀ c hsm (by
      intro p x hx u v w
      rw [ce p x hx,c0]) hcy hs hn
  intro p x hx H R h
  obtain ⟨e,he⟩ := (sourceOfMetric hg p).basis x hx
  have heq := hzero p x hx e he
  simp_rw [threeExterior_eq (cl hx h)] at heq
  exact (local_sign hom hx h he).2 heq

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
