import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonGauge

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  {H : Charts G Z η} {k : η} {c : κ → OpenPartialHomeomorph S ℂ}
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}


/-- Rescale only the relative form in holomorphic coordinates. -/
def rescaleChart {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {K : ι → B × E → B →L[ℝ] E} {J : ι → B × E → E →L[ℝ] E}
    {Φ : ι → B × E → E →L[ℝ] Z} {i : ι} {p : B × E} (a : ℂ)
    (C : AdaptedChart M K J Φ i p) :
    AdaptedChart M K J (fun j q => a • Φ j q) i p where
  chart := C.chart
  mem := C.mem
  first := C.first
  smooth := C.smooth
  inverseSmooth := C.inverseSmooth
  complexStructure := C.complexStructure
  a z := a • C.a z
  hol := C.hol.const_smul a
  relativeForm q h w := by
    simp only [smul_apply,C.relativeForm q h w]

def rescale (a : ℂ) (u : FixedTensor ι E Z) : FixedTensor ι E Z :=
  ⟨u.J,fun i x => a • u.Φ i x⟩

theorem rescale_fixed (a : ℂ) (h : fixedPair A H k M u) :
    fixedPair A H k M (rescale a u) := by
  obtain ⟨hp,hr,hf⟩ := h
  refine ⟨⟨hp.op,?_,hp.transition,?_,hp.rightHolomorphic,?_⟩,?_,?_⟩
  · intro b hb i x hx
    obtain ⟨hk,hj,hφ⟩ := hp.smooth b hb i x hx
    exact ⟨hk,hj,hφ.const_smul a⟩
  · intro b hb i j x hx hj w
    exact congrArg (fun z : Z => a • z) (hp.formOverlap b hb i j x hx hj w)
  · intro b hb i x hx
    obtain ⟨C,hC⟩ := hp.coordinates b hb i x hx
    exact ⟨rescaleChart a C,hC⟩
  · intro b hb i j k p g hi hk hj
    obtain ⟨C,D,hC,hD,hd⟩ := hr b hb i j k p g hi hk hj
    exact ⟨rescaleChart a C,rescaleChart a D,hC,hD,hd⟩
  · intro b hb i x hx
    obtain ⟨h₁,h₂⟩ := hf b hb i x hx
    constructor
    · intro z
      simp only [rescale,smul_apply,h₁,smul_zero]
    · intro g w
      simp only [rescale,smul_apply,h₂,map_smul]

theorem rescale_stable {a : ℂ} (ha : a ≠ 0) (h : stablePair A c H k M u) :
    stablePair A c H k M (rescale a u) := by
  refine ⟨rescale_fixed a h.1,h.2.1,?_⟩
  have hs := h.2.2
  simpa only [rescale,HiggsStable,HasParabolicDegree,invariantReduction_rescale ha] using hs

omit [Group G] [TopologicalSpace G] in
theorem tensor.rescale_tensor (a : ℂ) (h : tensor A B u v e) :
    tensor A B (rescale a u) (rescale a v) e := by
  intro i j x hx hj
  obtain ⟨hc,hg⟩ := h i j x hx hj
  exact ⟨hc,fun w => ⟨(hg w).1,congrArg (fun z : Z => a • z) (hg w).2⟩⟩

omit [Group G] [TopologicalSpace G] in
theorem gauge.rescale_gauge (a : ℂ) (h : gauge A B u v) :
    gauge A B (rescale a u) (rescale a v) := by
  obtain ⟨f,hp,ha,hf,hg⟩ := h
  exact ⟨f,hp,ha,hf.rescale_tensor a,hg.rescale_tensor a⟩

def scaleClass {a : ℂ} (ha : a ≠ 0) (x : stableClasses A c H k M) :
    stableClasses A c H k M :=
  Quot.lift (fun z : Subtype (stablePair A c H k M) =>
    Quot.mk _ (⟨_,rescale_stable ha z.property⟩ : Subtype (stablePair A c H k M))) (by
    intro x y h
    exact Quot.sound ((show gauge A A x.val y.val from h).rescale_gauge a)) x

theorem scaleClass_inv {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : b * a = 1)
    (x : stableClasses A c H k M) : scaleClass hb (scaleClass ha x) = x := by
  refine Quot.inductionOn x ?_
  intro z
  change Quot.mk _ (⟨rescale b (rescale a z.val),_⟩ : Subtype (stablePair A c H k M)) = Quot.mk _ z
  apply congrArg (Quot.mk _)
  exact Subtype.ext (by simp only [rescale,smul_smul,h,one_smul])

def scaleEquiv (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (k : η) (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    {a : ℂ} (ha : a ≠ 0) : stableClasses A c H k M ≃ stableClasses A c H k M where
  toFun := scaleClass ha
  invFun := scaleClass (inv_ne_zero ha)
  left_inv := scaleClass_inv ha (inv_ne_zero ha) (inv_mul_cancel₀ ha)
  right_inv := scaleClass_inv (inv_ne_zero ha) ha (mul_inv_cancel₀ ha)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
