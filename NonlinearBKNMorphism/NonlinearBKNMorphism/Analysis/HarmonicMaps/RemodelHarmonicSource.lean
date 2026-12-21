import NonlinearBKNMorphism.Analysis.HarmonicMaps.RemodelHarmonicTarget
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open NonlinearHodge.PaperGeometry TopologicalSpace ChartedSpace Filter Set
open scoped Manifold ContDiff Topology BigOperators
namespace NzLean.NonlinearHarmonicMetrics.Definition515.SourceRemodel
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- The carriers do not change when we replace the complex normed
coordinate model by a complex Euclidean model of the same dimension. -/
abbrev model (S : ComplexManifold.{u}) :=
  EuclideanSpace ℂ (ULift.{u} (Fin (Module.finrank ℂ S.model)))

def change (S : ComplexManifold.{u}) : S.model ≃L[ℂ] model S :=
  ((Module.finBasis ℂ S.model).equiv
    (EuclideanSpace.basisFun _ ℂ).toBasis Equiv.ulift.symm).toContinuousLinearEquiv

variable (S : ComplexManifold.{u}) [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

def realChange : S.model ≃L[ℝ] model S where
  toLinearEquiv := (change S).toLinearEquiv.restrictScalars ℝ
  continuous_toFun := (change S).continuous
  continuous_invFun := (change S).symm.continuous

theorem analyticCharts :
    letI := Remodel.charts (realChange S) S.carrier
    IsManifold 𝓘(ℂ,model S) ω S.carrier := by
  let inst := Remodel.charts (realChange S) S.carrier
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  let e := change S
  have hz' : e.symm z ∈ ((chartAt S.model x).symm.trans (chartAt S.model y)).source :=
    ⟨hz.1.1.2,hz.1.2.1⟩
  have hc := ModelWithCorners.contDiffWithinAt_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ,S.model)) (n := ω) x)
    (IsManifold.chart_mem_maximalAtlas y) (x := e.symm z)
    (by rw [ModelWithCorners.extendCoordChange_source]; exact ⟨e.symm z,hz',rfl⟩)
  rw [modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ] at hc
  exact (e.contDiff.contDiffAt.comp z
    (hc.comp z e.symm.contDiff.contDiffAt)).contDiffWithinAt

def base : ComplexManifold.{u} where
  carrier := S.carrier
  model := model S
  charted := Remodel.charts (realChange S) S.carrier
  smoothAtlas := analyticCharts S

def form (w : S.carrier → Bil S.model) : (base S).carrier → Bil (base S).model :=
  Remodel.metric (realChange S) w

section Transport
variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private def reparamL (L : V →L[ℝ] W) : Bil W →L[ℝ] Bil V :=
  ((L.precomp ℝ).postcomp V).comp (L.precomp (W →L[ℝ] ℝ))

private theorem closed {a : W → Bil W} (L : V →L[ℝ] W) {z : V}
    (hs : ContDiffAt ℝ ∞ a (L z)) (hd : closedAt a (L z)) :
    closedAt (reparamL L ∘ a ∘ L) z := by
  have he := (reparamL L).hasFDerivAt.comp z
    (((hs.differentiableAt (by simp)).hasFDerivAt).comp z L.hasFDerivAt)
  intro u v w
  rw [he.fderiv]
  exact hd (L u) (L v) (L w)

end Transport

/-- Real inner product on the new model. The original norm need not
satisfy the parallelogram identity. -/
abbrev realInner : InnerProductSpace ℝ (base S).model :=
  InnerProductSpace.rclikeToReal ℂ (model S)

private theorem smoothClosed {W V P : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] [ChartedSpace W P] (e : W ≃L[ℝ] V)
    {w : P → Bil W} (h : SmoothClosed w) :
    letI := Remodel.charts e P
    SmoothClosed (Remodel.metric e w) := by
  let inst := Remodel.charts e P
  refine ⟨fun y u v => h.1 y (e.symm u) (e.symm v),?_⟩
  intro p z hz
  have hm : e.symm z ∈ (chartAt W p).target := hz.2
  obtain ⟨hs,hd⟩ := h.2 p (e.symm z) hm
  have he : twoChart (Remodel.metric e w) p =
      reparamL e.symm.toContinuousLinearMap ∘ twoChart w p ∘ e.symm := by
    funext r
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact Remodel.pairing e w p r u v
  rw [he]
  refine ⟨?_,closed _ hs hd⟩
  exact (reparamL e.symm.toContinuousLinearMap).contDiff.contDiffAt.comp _
    (hs.comp _ e.symm.contDiff.contDiffAt)

/-- The transported two-form is Kähler, including closedness in
the new charts, with the same choice of complex structure. -/
theorem kahler {w : S.carrier → Bil S.model} (h : IsKahler w) :
    IsKahler (form S w) := by
  let e := realChange S
  have hI (v : model S) : e.symm (Complex.I • v) = Complex.I • e.symm v :=
    (change S).symm.map_smul Complex.I v
  refine ⟨smoothClosed (P := S.carrier) (w := w) e h.1,?_,?_⟩
  · change ∀ (p : S.carrier) (u v : model S),
      w p (e.symm (Complex.I • u)) (e.symm (Complex.I • v)) =
        w p (e.symm u) (e.symm v)
    intro p u v
    rw [hI,hI]
    exact h.2.1 _ _ _
  change ∀ (p : S.carrier) (v : model S), v ≠ 0 →
    0 < w p (e.symm v) (e.symm (Complex.I • v))
  intro p v hv
  rw [hI]
  exact h.2.2 p _ (fun he => hv (e.symm.injective (he.trans (map_zero _).symm)))

section Tension
variable {W V F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull back a vanishing tension equation by a linear coordinate change.
Transport the basis and the connection, keeping the entries of the
inverse metric in that transported basis. -/
theorem zeroTension (e : W ≃L[ℝ] V) {g : V → V → V → ℝ}
    {m : F → F → F → ℝ} {h : V → F} {b : W}
    (hh : zeroTensionInCharts g m h (e b)) :
    zeroTensionInCharts (fun x u v => g (e x) (e u) (e v)) m (h ∘ e) b := by
  obtain ⟨hs,n,c,a,ΓB,ΓT,hi,hB,hT,ht⟩ := hh
  let Δ (u v : W) := e.symm (ΓB (e u) (e v))
  have hk := Remodel.koszul e.symm hB
  rw [e.symm_apply_apply] at hk
  refine ⟨hs.comp b e.contDiff.contDiffAt,n,c.map e.symm.toLinearEquiv,a,Δ,ΓT,?_,hk,hT,?_⟩
  · intro i j
    have he (k) : e (c.map e.symm.toLinearEquiv k) = c k := e.apply_symm_apply _
    simp only [he]
    exact hi i j
  have he (u v : V) :
      HarmonicReduction.covariantHessian Δ ΓT (h ∘ e) b (e.symm u) (e.symm v) =
      HarmonicReduction.covariantHessian ΓB ΓT h (e b) u v := by
    have hΔ : HarmonicReduction.covariantHessian Δ ΓB e b (e.symm u) (e.symm v) = 0 := by
      have hd : fderiv ℝ e = fun _ => (e : W →L[ℝ] V) := funext fun _ => e.fderiv
      unfold HarmonicReduction.covariantHessian
      rw [hd]
      simp [Δ]
    rw [HarmonicReduction.covariantHessian_comp_add Δ ΓB ΓT e h b _ _
      e.contDiff.contDiffAt (hs.of_le (by simp)),hΔ,map_zero,zero_add,e.fderiv]
    exact congrArg₂ (HarmonicReduction.covariantHessian ΓB ΓT h (e b))
      (e.apply_symm_apply _) (e.apply_symm_apply _)
  change (∑ i, ∑ j, a i j • HarmonicReduction.covariantHessian Δ ΓT (h ∘ e)
    b (e.symm (c i)) (e.symm (c j))) = 0
  simp only [he]
  exact ht

end Tension

private theorem pairing {W V P : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] [ChartedSpace W P] (e : W ≃L[ℝ] V)
    (g : P → W → W → ℝ) (p : P) (z u v : W) :
    letI := Remodel.charts e P
    chartPairing (fun x a b => g x (e.symm a) (e.symm b)) p (e z) (e u) (e v) =
      chartPairing g p z u v := by
  let inst := Remodel.charts e P
  let y := (chartAt W p).symm (e.symm (e z))
  let f := chartAt W y ∘ (chartAt W p).symm
  change g y (e.symm (fderiv ℝ (e ∘ f ∘ e.symm) (e z) (e u)))
    (e.symm (fderiv ℝ (e ∘ f ∘ e.symm) (e z) (e v))) = _
  rw [Remodel.derivative,Remodel.derivative]
  simp only [f,y,e.symm_apply_apply]
  rfl

section Sheets
variable {D : Type u} [TopologicalSpace D]
    {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] [ChartedSpace V P]

theorem sheets (π : D → S.carrier) (w : S.carrier → Bil S.model)
    (m : P → Bil V) (h : D → P)
    (hh : harmonicInSheets (base S) π (form S w) m h) :
    harmonicInSheets S π w m h := by
  let e := realChange S
  let g := fun (x : S.carrier) (u v : S.model) => w x u (Complex.I • v)
  let g' := fun (x : S.carrier) (u v : model S) => g x (e.symm u) (e.symm v)
  have hI (v : model S) : e.symm (Complex.I • v) = Complex.I • e.symm v :=
    (change S).symm.map_smul Complex.I v
  have hg : (fun (x : S.carrier) (u v : model S) =>
      w x (e.symm u) (e.symm (Complex.I • v))) = g' := by
    funext x u v
    rw [hI]
  refine ⟨hh.1,fun d => ?_⟩
  let x := π d
  let χ := chartAt S.model x
  let b := χ x
  let φ := chartAt V (h d)
  obtain ⟨σ,hb,hσ,ht⟩ := hh.2 d
  refine ⟨σ ∘ e,hb,?_,?_⟩
  · have hσ' : ∀ᶠ z in 𝓝 (e b), ContinuousAt σ z ∧ π (σ z) = χ.symm (e.symm z) := hσ
    filter_upwards [(e.continuous.continuousAt (x := b)).tendsto.eventually hσ'] with z hz
    exact ⟨hz.1.comp e.continuous.continuousAt, hz.2.trans (congrArg χ.symm (e.symm_apply_apply z))⟩
  let inst := Remodel.charts e S.carrier
  change zeroTensionInCharts
    (chartPairing (fun (s : S.carrier) (u v : model S) =>
      w s (e.symm u) (e.symm (Complex.I • v))) x)
    (chartPairing (fun y u v => m y u v) (h d)) (fun z => φ (h (σ z))) (e b) at ht
  rw [hg] at ht
  have eq : (fun z u v => chartPairing g' x (e z) (e u) (e v)) = chartPairing g x :=
    funext fun z => funext fun u => funext fun v => pairing e g x z u v
  have ht' := zeroTension e ht
  rw [eq] at ht'
  exact ht'

end Sheets

/-- A map satisfying the harmonic equation in the Euclidean source model
satisfies Definition 5.15 on the original source, for exactly the same
quotient, projection and target geometry. -/
theorem harmonic (G : ComplexManifold.{u}) [NormedSpace ℝ G.model] [Group G.carrier]
    {D : Type u} [TopologicalSpace D] (π : D → S.carrier)
    (w : S.carrier → Bil S.model) (K : Subgroup G.carrier)
    (v : D → G.carrier ⧸ K)
    (hh : harmonicOnQuotient (base S) G π (form S w) K v) :
    harmonicOnQuotient S G π w K v := by
  let : TopologicalSpace (G.carrier ⧸ K) :=
    TopologicalSpace.coinduced (QuotientGroup.mk : G.carrier → G.carrier ⧸ K)
      (inferInstance : TopologicalSpace G.carrier)
  obtain ⟨n,A,m,hg,hv⟩ := hh
  let : ChartedSpace (Fin n → ℝ) (G.carrier ⧸ K) := A
  exact ⟨n,A,m,hg,sheets S π w m v hv⟩

end NzLean.NonlinearHarmonicMetrics.Definition515.SourceRemodel
end
