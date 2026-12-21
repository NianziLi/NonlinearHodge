import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveSmoothAssembly

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y]

variable {c d : Patch n Y} {L K : Set (Coord n)}

omit [T2Space Y] in
theorem decayOfSmallError {f g : ℝ → Coord n → ℝ} (h : SmallError K f)
    (hk : MeasurableSet K)
    (hm : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (g ε) ((chartLebesgue n).restrict K))
    (he : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂chartLebesgue n, x ∈ K → f ε x = g ε x) :
    ChartDecay (fun ε => K.indicator (g ε)) := by
  have hm' : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (f ε) ((chartLebesgue n).restrict K) := by
    filter_upwards [hm,he] with ε hε he'
    exact hε.congr (EventuallyEq.symm ((ae_restrict_iff' hk).mpr he'))
  have hd := h.decay hk hm'
  have hs : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂chartLebesgue n,
      K.indicator (f ε) x ^ 2 = K.indicator (g ε) x ^ 2 := by
    filter_upwards [he] with ε he'
    filter_upwards [he'] with x hx
    by_cases h : x ∈ K
    · rw [indicator_of_mem h,indicator_of_mem h,hx h]
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  refine ⟨?_,?_⟩
  · filter_upwards [hd.1,hs] with ε hi hs'
    exact hi.congr hs'
  · apply hd.2.congr'
    filter_upwards [hs] with ε hε
    exact integral_congr_ae hε

def inputError (A : AtlasPartition n Y) (u : OneForm n Y)
    (b : A.points → ℝ → Coord n → Covector n) (p : A.points) (ε : ℝ)
    (x : Coord n) : Covector n :=
  b p ε x - chartCut A p x • u (A.chart p) x

def formError (A : AtlasPartition n Y) (u : OneForm n Y)
    (b : A.points → ℝ → Coord n → Covector n) (p : A.points) (ε : ℝ)
    (x : Coord n) : Bilinear n :=
  localExterior (b p ε) x - cutExterior (chartCut A p) (u (A.chart p)) x

omit [T2Space Y] in
theorem projected_sub (e : Fin n → Coord n) (S T : Bilinear n)
    (r : Option (PairIndex n)) :
    projected e (S-T) r = projected e S r - projected e T r := by
  cases r with
  | none => simp [projected,sub_apply,Finset.sum_sub_distrib]
  | some j =>
    simp only [projected]
    cases slots j with
    | none => simp
    | some i =>
      simp only [sub_apply]
      ring

variable {om : Forms n Y} {u : OneForm n Y} {A : AtlasPartition n Y}
  {e : A.points → Coord n → Fin n → Coord n}
  {Q : A.points → Set (Coord n)} {b : A.points → ℝ → Coord n → Covector n}

omit [T2Space Y] in
theorem patch_errors
    (hp : ∀ p, PatchApproximation om u (A.chart p) (chartCut A p) (e p) (Q p) (b p))
    (p : A.points) :
    (∀ v, ChartDecay (fun ε x => inputError A u b p ε x v)) ∧
    (∀ r, ChartDecay (fun ε x => projected (e p x) (formError A u b p ε x) r)) ∧
    (∀ ε x v, formError A u b p ε x v v = 0) ∧
    (∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ x ∉ Q p, inputError A u b p ε x = 0) ∧
    (∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ x ∉ Q p, formError A u b p ε x = 0) := by
  obtain ⟨_,_,_,_,hχ,hb,ha,hd⟩ := hp p
  refine ⟨ha,?_,?_,?_,?_⟩
  · intro r
    simp only [formError,projected_sub]
    exact hd r
  · intro ε x v
    simp only [formError,sub_apply,localExterior,cutExterior,altJet_apply,sub_self]
  · filter_upwards [hb] with ε hε x hx
    have h₁ : x ∉ tsupport (chartCut A p) := fun h => hx (hχ h)
    have h₂ : x ∉ tsupport (b p ε) := fun h => hx (hε.2 h)
    simp [inputError,image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂]
  · filter_upwards [hb] with ε hε x hx
    have h₁ : x ∉ tsupport (fderiv ℝ (chartCut A p)) :=
      fun h => hx (hχ (tsupport_fderiv_subset ℝ h))
    have h₂ : x ∉ tsupport (fderiv ℝ (b p ε)) :=
      fun h => hx (hε.2 (tsupport_fderiv_subset ℝ h))
    ext v w
    simp [formError,localExterior,cutExterior,
      image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂]

omit [T2Space Y] in
theorem inputError_eval (A : AtlasPartition n Y) (u : OneForm n Y)
    (b : A.points → ℝ → Coord n → Covector n)
    (c : Patch n Y) (p : A.points) (ε : ℝ) (x v : Coord n) :
    onOverlap₁ c (A.chart p) (inputError A u b p ε) x v =
      onOverlap₁ c (A.chart p) (b p ε) x v -
      onOverlap₁ c (A.chart p) (fun z => chartCut A p z • u (A.chart p) z) x v := by
  unfold onOverlap₁
  split <;> simp [inputError]

omit [T2Space Y] in
theorem formError_eval (A : AtlasPartition n Y) (u : OneForm n Y)
    (b : A.points → ℝ → Coord n → Covector n)
    (c : Patch n Y) (p : A.points) (ε : ℝ) (x v w : Coord n) :
    onOverlap₂ c (A.chart p) (formError A u b p ε) x v w =
      onOverlap₂ c (A.chart p) (localExterior (b p ε)) x v w -
      onOverlap₂ c (A.chart p) (cutExterior (chartCut A p) (u (A.chart p))) x v w := by
  unfold onOverlap₂
  split <;> simp [formError]

def assembledFamily (A : AtlasPartition n Y) (b : A.points → ℝ → Coord n → Covector n)
    (ε : ℝ) : OneForm n Y := assemble A (fun p => b p ε)

theorem assembled_smooth
    (hp : ∀ p, PatchApproximation om u (A.chart p) (chartCut A p) (e p) (Q p) (b p))
    (hp' : PatchCancellation A u) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), SmoothCovectorField (assembledFamily A b ε) ∧
    ∀ c : Patch n Y, SmoothPatch c → ∀ᵐ x ∂chartLebesgue n, x ∈ c.dom →
      ∀ v w, (∑ p, onOverlap₂ c (A.chart p) (formError A u b p ε) x v w) =
        localExterior (assembledFamily A b ε c) x v w := by
  have he := eventually_all.mpr (fun p => (hp p).2.2.2.2.2.1)
  filter_upwards [he] with ε hε
  obtain ⟨hs,hd⟩ := assemble_smooth_exterior A
    (fun p => (hp p).2.2.1) (fun p => (hp p).2.2.2.1) hε
  refine ⟨hs, fun c hc => ?_⟩
  filter_upwards [hp' c hc] with x hx h v w
  simp only [formError_eval, Finset.sum_sub_distrib, (hx h).2 v w, sub_zero]
  exact (hd c hc x h v w).symm

omit [T2Space Y] in
private lemma smooth_exterior_cont {a : OneForm n Y} (ha : SmoothCovectorField a)
    (hc : SmoothPatch c) (hL : L ⊆ c.dom) {V W : Coord n → Coord n}
    (hv : ContinuousOn V L) (hw : ContinuousOn W L) :
    ContinuousOn (fun x => localExterior (a c) x (V x) (W x)) L := by
  have hd : ContinuousOn (fderiv ℝ (a c)) L :=
    fun x hx => ((ha.1 c hc x (hL hx)).continuousAt_fderiv (by simp)).continuousWithinAt
  simp only [localExterior,altJet_apply]
  exact ((hd.clm_apply hv).clm_apply hw).sub ((hd.clm_apply hw).clm_apply hv)

theorem assembled_input
    (hp : ∀ p, PatchApproximation om u (A.chart p) (chartCut A p) (e p) (Q p) (b p))
    (hp' : PatchCancellation A u) (hc : SmoothPatch c)
    (hL : IsCompact L) (hLc : L ⊆ c.dom)
    (hu : MemLp (u c) 2 ((chartLebesgue n).restrict L)) (v : Coord n) :
    ChartDecay (fun ε => L.indicator (fun x => assembledFamily A b ε c x v - u c x v)) := by
  have h (p : A.points) :=
    onOverlapOne_decay hc (A.smooth_chart p) hL hLc (hp p).2.2.1 (hp p).2.2.2.1
      (patch_errors hp p).1 (patch_errors hp p).2.2.2.1 v
  apply decayOfSmallError (SmallError.sum h) hL.measurableSet
  · filter_upwards [assembled_smooth hp hp'] with ε hε
    have hs : ContinuousOn (fun x => assembledFamily A b ε c x v) L := fun x hx =>
      ((hε.1.1 c hc x (hLc hx)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
    have hv : Continuous (fun l : Covector n => l v) := continuous_id.clm_apply continuous_const
    exact (hs.aestronglyMeasurable hL.measurableSet).sub
      (hv.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  · refine Eventually.of_forall fun ε => ?_
    filter_upwards [hp' c hc] with x hx hl
    simp only [inputError_eval, Finset.sum_sub_distrib, (hx (hLc hl)).1 v]
    rw [assembledFamily,assemble_eval]

theorem assembled_anti
    (hp : ∀ p, PatchApproximation om u (A.chart p) (chartCut A p) (e p) (Q p) (b p))
    (hp' : PatchCancellation A u) (ho : Kahler om) (hc : SmoothPatch c)
    (hL : IsCompact L) (hLc : L ⊆ c.dom) (v w : Coord n) :
    ChartDecay (fun ε => L.indicator (fun x =>
      anti (localExterior (assembledFamily A b ε c) x) v w)) := by
  have h (p : A.points) :=
    onOverlapAnti_decay ho hc (A.smooth_chart p) hL hLc (hp p).2.2.1 (hp p).2.2.2.1
      (hp p).1 (hp p).2.1 (patch_errors hp p).2.2.1
      (fun r => (patch_errors hp p).2.1 (some r)) (patch_errors hp p).2.2.2.2 v w
  apply decayOfSmallError (SmallError.sum h) hL.measurableSet
  · filter_upwards [assembled_smooth hp hp'] with ε hε
    have H (i j : Coord n) :=
      smooth_exterior_cont hε.1 hc hLc (continuousOn_const (c := i)) (continuousOn_const (c := j))
    simp only [anti_apply]
    exact (continuousOn_const.mul ((H v w).sub (H (Complex.I • v) (Complex.I • w)))).aestronglyMeasurable
      hL.measurableSet
  · filter_upwards [assembled_smooth hp hp'] with ε hε
    filter_upwards [hε.2 c hc] with x hx hl
    have hi (p : A.points) := anti_change hc (A.smooth_chart p) (formError A u b p ε)
      (hLc hl) v w
    simp only [hi, ← Finset.mul_sum, Finset.sum_sub_distrib, hx (hLc hl), anti_apply]

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

theorem assembled_trace
    (hp : ∀ p, PatchApproximation om u (A.chart p) (chartCut A p) (e p) (Q p) (b p))
    (hp' : PatchCancellation A u) (ho : Kahler om) (hc : SmoothPatch c)
    (hL : IsCompact L) (hLc : L ⊆ c.dom) {a : Coord n → Fin n → Coord n}
    (ha : ∀ i, ContinuousOn (fun z => a z i) c.dom)
    (haa : ∀ z ∈ c.dom, Adapted (om c z) (a z)) :
    ChartDecay (fun ε => L.indicator (fun x =>
      projected (a x) (localExterior (assembledFamily A b ε c) x) none)) := by
  have h (p : A.points) :=
    onOverlapTrace_decay ho hc (A.smooth_chart p) hL hLc (hp p).2.2.1 (hp p).2.2.2.1
      haa (hp p).2.1 (patch_errors hp p).2.2.1
      ((patch_errors hp p).2.1 none) (patch_errors hp p).2.2.2.2
  apply decayOfSmallError (SmallError.sum h) hL.measurableSet
  · filter_upwards [assembled_smooth hp hp'] with ε hε
    have H (i : Fin n) := smooth_exterior_cont hε.1 hc hLc ((ha i).mono hLc)
      (((ha i).mono hLc).const_smul Complex.I)
    simp only [projected]
    exact (continuousOn_finsetSum _ (fun i _ => H i)).aestronglyMeasurable hL.measurableSet
  · filter_upwards [assembled_smooth hp hp'] with ε hε
    filter_upwards [hε.2 c hc] with x hx hl
    rw [Finset.sum_comm]
    simp only [hx (hLc hl),projected]

/-- A single global smooth family with strong graph convergence on compact
subsets of every smooth holomorphic chart. The trace is tested in any continuous
adapted frame, and the anti-invariant part in any two constant directions. -/
def StrongGraphApproximation (om : Forms n Y) (u : OneForm n Y)
    (g : ℝ → OneForm n Y) : Prop :=
  (∀ᶠ ε in 𝓝[≠] (0 : ℝ), SmoothCovectorField (g ε)) ∧
  ∀ c : Patch n Y, SmoothPatch c → ∀ L, IsCompact L → L ⊆ c.dom →
    (∀ v : Coord n, ChartDecay (fun ε => L.indicator (fun x => g ε c x v - u c x v))) ∧
    (∀ v w : Coord n, ChartDecay (fun ε => L.indicator (fun x =>
      anti (localExterior (g ε c) x) v w))) ∧
    ∀ a : Coord n → Fin n → Coord n, (∀ i, ContinuousOn (fun z => a z i) c.dom) →
      (∀ z ∈ c.dom, Adapted (om c z) (a z)) →
      ChartDecay (fun ε => L.indicator (fun x => projected (a x) (localExterior (g ε c) x) none))

theorem strongGraphApproximation [CompactSpace Y] [BorelSpace Y]
    (ho : Kahler om) (hu : Compatible u)
    (hl : ∀ c : Patch n Y, SmoothPatch c → ∀ K, IsCompact K → K ⊆ c.dom →
      MemLp (u c) 2 ((chartLebesgue n).restrict K))
    (ht : Primitive om u) (ha : TypeOneOne u) :
    ∃ g : ℝ → OneForm n Y, StrongGraphApproximation om u g := by
  obtain ⟨A,e,Q,b,hp,hp'⟩ := atlasApproximation ho hu hl ht ha
  refine ⟨assembledFamily A b, (assembled_smooth hp hp').mono fun _ h => h.1,
    fun c hc L hk hi => ?_⟩
  exact ⟨assembled_input hp hp' hc hk hi (hl c hc L hk hi),
    assembled_anti hp hp' ho hc hk hi,fun _ he ha => assembled_trace hp hp' ho hc hk hi he ha⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
