import NonlinearBKNMorphism.Geometry.Subfibrations.CompactBranchCoordinates
import NonlinearBKNMorphism.Geometry.Subfibrations.FiniteCoordinates
import NonlinearBKNMorphism.Examples.Subfibrations.CoveringDegree

/-!
# Finite unramified covering over the regular values

Compactness of the source and discrete fibers imply local
semi-finiteness. Equal-dimensional Sard in a countable family of
charts gives a dense set of values all of whose preimages are regular.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.CompactBranch

open Set Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff

variable {D B T S : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℂ,D) 1 T]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    {p : T → S} (hp : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

local notation "I₁" => 𝓘(ℂ,D)
local notation "I₂" => 𝓘(ℂ,B)

open MeasureTheory ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

set_option maxHeartbeats 1200000

include hp in
theorem regular_diffeomorph (x : T) (hx : x ∉ ramification D B p) :
    IsLocalDiffeomorphAt I₁ I₂ ∞ p x := by
  let _ := FiniteDimensional.completeSpace ℂ D
  let a := chartAt D x
  let c := chartAt B (p x)
  let f := expression D B p x (p x)
  have ha : x ∈ a.source := mem_chart_source _ _
  have hc : p x ∈ c.source := mem_chart_source _ _
  have hz : a x ∈ domain D B p x (p x) := by
    refine ⟨a.map_source ha,?_⟩
    change p (a.symm (a x)) ∈ c.source
    rwa [a.left_inv ha]
  have hf : f (a x) = c (p x) := by
    change c (p (a.symm (a x))) = _
    rw [a.left_inv ha]
  have hu : Function.Bijective (fderiv ℂ f (a x)) :=
    (expression_regular hp x (p x) hz).mpr (by
      rw [show (chartAt D x).symm (a x) = x from a.left_inv ha]
      exact hx)
  let E := (LinearEquiv.ofBijective (fderiv ℂ f (a x)).toLinearMap hu).toContinuousLinearEquiv
  have hd : HasFDerivAt f (E : D →L[ℂ] B) (a x) := (expression_hol hp x (p x) hz).hasFDerivAt
  have hh : ContDiffAt ℂ 1 f (a x) := (expression_analytic hp x (p x) _ hz).contDiffAt
  let k := hh.toOpenPartialHomeomorph f hd one_ne_zero
  have hk : a x ∈ k.source := hh.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have hi : ContDiffAt ℂ 1 k.symm (c (p x)) := hf ▸ hh.to_localInverse hd one_ne_zero
  let e := (a.trans k).trans c.symm
  have he : x ∈ e.source := ⟨⟨ha,hk⟩,show f (a x) ∈ c.target from hf ▸ c.map_source hc⟩
  have hr : ∀ᶠ y in 𝓝 (p x), MDifferentiableAt I₂ I₁ e.symm y := by
    have hm : k.symm (c (p x)) ∈ a.target := by
      rw [← hf,show k.symm (f (a x)) = a x from k.left_inv hk]
      exact a.map_source ha
    filter_upwards [c.open_source.mem_nhds hc,
      (c.continuousAt hc).eventually (hi.eventually (by simp)),
      (hi.continuousAt.comp (c.continuousAt hc)).eventually
        (a.open_target.eventually_mem hm)] with y hy h₁ h₂
    have h₃ : MDifferentiableAt I₂ I₁ k.symm (c y) :=
      mdifferentiableAt_iff_differentiableAt.mpr h₁.differentiableAt_one
    exact ((mdifferentiable_chart (I := I₁) x).mdifferentiableAt_symm h₂).comp y
      (h₃.comp y ((mdifferentiable_chart (I := I₂) (p x)).mdifferentiableAt hy))
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp hr
  let d := (e.symm.restrOpen U ho).symm
  let g := d.restrOpen (p ⁻¹' c.source) (c.open_source.preimage hp.continuous)
  have h₀ : ∀ y ∈ e.source, p y ∈ c.source → p y = e y := by
    intro y h h'
    change p y = c.symm (c (p (a.symm (a y))))
    rw [a.left_inv h.1.1,c.left_inv h']
  have hxg : x ∈ g.source := ⟨⟨he,show e x ∈ U by rw [← h₀ _ he hc]; exact hy⟩,hc⟩
  have hpg : EqOn p g g.source := fun y h => h₀ y h.1.1 h.2
  have hg : ContMDiffOn I₂ I₁ ∞ g.symm g.target := by
    apply holomorphic_smoothOn g.open_target
    exact fun y h => (show MDifferentiableAt I₂ I₁ g.symm y from hU h.1.2).mdifferentiableWithinAt
  exact ⟨⟨g.toPartialEquiv,g.open_source,g.open_target,
    (holomorphic_smooth hp).contMDiffOn.congr hpg.symm,hg⟩,hxg,hpg⟩

include hp in
theorem regular_values_dense [SecondCountableTopology T]
    (dim : Module.finrank ℂ D = Module.finrank ℂ B) :
    Dense (branch D B p)ᶜ := by
  let _ : MeasurableSpace D := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  let _ : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
  let μ : Measure D := Measure.addHaar
  let e := ContinuousLinearEquiv.ofFinrankEq dim.symm
  obtain ⟨R,hR,hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun a : T => (chartAt D a).source)
    (fun a => (chartAt D a).open_source.mem_nhds (mem_chart_source _ _))
  let _ : Countable R := hR.to_subtype
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨s,hs⟩
  let c := chartAt B s
  let F := fun a : T => e ∘ expression D B p a s
  have good : ∀ᵐ z ∂μ, ∀ i : R, ∀ t ∈ domain D B p i.val s, F i.val t = z →
      Function.Injective (fderiv ℂ (F i.val) t) :=
    ae_all_iff.mpr fun i => ae_regular_value μ _ _
      (fun t ht => e.differentiableAt.comp t (expression_hol hp i.val s ht))
  have hn : (e '' (c '' (c.source ∩ U))).Nonempty :=
    ⟨e (c s),c s,⟨s,⟨mem_chart_source _ _,hs⟩,rfl⟩,rfl⟩
  obtain ⟨_,⟨_,⟨q,⟨hq,hu⟩,rfl⟩,rfl⟩,hz⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae
      ((e.isOpenMap _ (c.isOpen_image_source_inter ho)).measure_ne_zero μ hn)
      (ae_restrict_of_ae good)
  refine ⟨q,hu,?_⟩
  rintro ⟨x,hx,rfl⟩
  have h : x ∈ ⋃ a ∈ R, (chartAt D a).source := by rw [hcov]; trivial
  obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp h
  let k := chartAt D a
  have ht : k x ∈ domain D B p a s := by
    refine ⟨k.map_source hx',?_⟩
    change p (k.symm (k x)) ∈ c.source
    rwa [k.left_inv hx']
  have he : F a (k x) = e (c (p x)) := by
    change e (c (p (k.symm (k x)))) = _
    rw [k.left_inv hx']
  have hi := hz ⟨a,ha⟩ _ ht he
  have h₀ : jac (F a) (k x) = 0 :=
    (jac_zero hp e a s ht).mpr (by
      rw [show (chartAt D a).symm (k x) = x from k.left_inv hx']
      exact hx)
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h₀) (LinearMap.ker_eq_bot.mpr hi)

section Compact

variable [CompactSpace T] [T2Space S]

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ B] [IsManifold I₁ 1 T] [IsManifold I₂ 1 S] in
include hp in
theorem finite_fibers (hd : ∀ s, IsDiscrete (p ⁻¹' {s})) (s : S) :
    (p ⁻¹' {s}).Finite :=
  (isClosed_singleton.preimage hp.continuous).isCompact.finite (hd s)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ B] [IsManifold I₁ 1 T] [IsManifold I₂ 1 S] in
include hp in
theorem locallySemiFinite (hd : ∀ s, IsDiscrete (p ⁻¹' {s})) : LocallySemiFinite p :=
  locallySemiFinite_of_proper hp.continuous.isProperMap (finite_fibers hp hd)

include hp in
theorem covering [T2Space T] :
    IsLocalDiffeomorphOn I₁ I₂ ∞ p (p ⁻¹' (branch D B p)ᶜ) ∧
      IsCoveringMapOn p (branch D B p)ᶜ ∧
      IsCoveringMap ((branch D B p)ᶜ.restrictPreimage p) := by
  have h : IsLocalDiffeomorphOn I₁ I₂ ∞ p (p ⁻¹' (branch D B p)ᶜ) :=
    fun x => regular_diffeomorph hp x.val (fun h => x.property ⟨_,h,rfl⟩)
  have h' := IsCoveringMapOn.of_isLocalHomeomorphOn hp.continuous h.isLocalHomeomorphOn
  exact ⟨h,h',h'.isCoveringMap_restrictPreimage⟩

include hp in
theorem branch_closed (dim : Module.finrank ℂ D = Module.finrank ℂ B) :
    IsClosed (branch D B p) :=
  hp.continuous.isClosedMap _ (ramification_analytic hp dim).closed

include hp in
theorem degree_locally_constant [T2Space T]
    {s : S} (hs : s ∉ branch D B p) :
    ∀ᶠ y in 𝓝 s, (p ⁻¹' {y}).ncard = (p ⁻¹' {s}).ncard := by
  exact Subexamples.MultiSection.sheets_evenly_covered ((covering hp).2.1 s hs)

include hp in
/-- The finite-map and unramified-covering assertions of Remark 5.2(i).
The zero-dimensional fiber condition is expressed by discreteness. -/
theorem compact_branch [T2Space T] [SecondCountableTopology T] [Nonempty S]
    (dim : Module.finrank ℂ D = Module.finrank ℂ B)
    (onto : Function.Surjective p) (hd : ∀ s, IsDiscrete (p ⁻¹' {s})) :
    IsProperMap p ∧ (∀ s, (p ⁻¹' {s}).Finite) ∧ LocallySemiFinite p ∧
    LocallyPrincipal D (ramification D B p) ∧ IsClosed (ramification D B p) ∧
    ramification D B p ≠ univ ∧ IsOpen (branch D B p)ᶜ ∧ Dense (branch D B p)ᶜ ∧
    IsLocalDiffeomorphOn I₁ I₂ ∞ p (p ⁻¹' (branch D B p)ᶜ) ∧
    IsCoveringMapOn p (branch D B p)ᶜ ∧
    IsCoveringMap ((branch D B p)ᶜ.restrictPreimage p) := by
  have ha := ramification_analytic hp dim
  have hr := regular_values_dense hp dim
  refine ⟨hp.continuous.isProperMap,finite_fibers hp hd,locallySemiFinite hp hd,ha,ha.closed,
    ?_,(branch_closed hp dim).isOpen_compl,hr,covering hp⟩
  obtain ⟨y,hy⟩ := hr.nonempty
  obtain ⟨x,rfl⟩ := onto y
  exact fun h => hy ⟨x,h.symm ▸ mem_univ _,rfl⟩

end Compact

end NonlinearBKNMorphism.Subfibrations.CompactBranch
