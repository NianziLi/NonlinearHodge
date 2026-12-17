import ComplexFiberBundle.Geometry.HodgeVariation.CanonicalFrameFunctions
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCoordinatesSmooth

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P E S G ι κ η α Z : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) α} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {u : FixedTensor ι E Z}

variable (U : FramedAtlas A j H u) (pr : Principal A D H)

open BundleTypes ProductChart

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {x : M}

omit [Group G] in
theorem into_germ {f g : M → G} (hf : Into H f x) (he : g =ᶠ[𝓝 x] f) : Into H g x := by
  refine ⟨hf.1.congr he.symm,?_⟩
  intro k hk
  rw [he.self_of_nhds] at hk
  apply (hf.2 k hk).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact congrArg (H.c k) hy

omit [Group G] in
theorem into_fixed (H : Charts G Z η) (x : M) (g : G) : Into H (fun _ => g) x :=
  ⟨continuousAt_const,fun _ _ => contDiffAt_const⟩

theorem curve_image_smooth (hj : CurveCompatible j D) {b : M → S} (hb : Into D b x)
    {i : κ} (hi : b x ∈ (j.e i).source) : ContDiffAt ℝ ∞ (j.e i ∘ b) x := by
  obtain ⟨t,ht⟩ := D.cover (b x)
  have hd := (hj i t (b x) hi ht).1
  apply (hd.comp (f := D.c t ∘ b) x (hb.2 t ht)).congr_of_eventuallyEq
  filter_upwards [hb.1.eventually ((D.c t).open_source.eventually_mem ht)] with y hy
  simp only [Function.comp_apply,(D.c t).left_inv hy]

theorem curve_preimage_smooth (hj : CurveCompatible j D) {z : M → ℂ}
    (hz : ContDiffAt ℝ ∞ z x) {i : κ} (hi : z x ∈ (j.e i).target) :
    Into D ((j.e i).symm ∘ z) x := by
  refine ⟨((j.e i).symm.continuousAt hi).comp hz.continuousAt,?_⟩
  intro t ht
  have hd := (hj i t ((j.e i).symm (z x)) ((j.e i).map_target hi) ht).2
  rw [(j.e i).right_inv hi] at hd
  exact hd.comp (f := z) x hz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Read the given frame in any fixed smooth principal trivialization.
The local section is smooth because it is holomorphic in the adapted
charts of the fixed Higgs pair. -/
theorem frame_gauge_into (hu : fixedPair A H e F u)
    {s : S} (C : PrincipalPatch A D H s) {i : κ} {z : M → ℂ}
    (hz : ContDiffAt ℝ ∞ z x) (hi : z x ∈ (j.e i).target)
    (hv : (j.e i).symm (z x) ∈ C.V) :
    Into H (fun y => C.ρ (U.σ i (z y))) x := by
  obtain ⟨l,hl⟩ := A.cover (U.σ i (z x))
  have hσ : ContDiffAt ℝ ∞ ((A.c l) ∘ U.σ i) (z x) := by
    refine inFrame_smooth (c := j.e i) ?_ hu hl
    filter_upwards [(j.e i).open_target.eventually_mem hi] with w hw
    exact ⟨U.φ i w,(U.frame i w hw).1⟩
  let f := fun y => A.c l (U.σ i (z y))
  have hf : ContDiffAt ℝ ∞ f x := hσ.comp (f := z) x hz
  have h₁ : f x ∈ (A.c l).target := (A.c l).map_source hl
  have h₂ : A.π ((A.c l).symm (f x)) ∈ C.V := by
    simp only [f,(A.c l).left_inv hl,(U.frame i _ hi).1.2.1]
    exact hv
  have hc : ContinuousAt (U.σ i ∘ z) x :=
    (U.frame i _ hi).1.2.2.1.comp (f := z) hz.continuousAt
  apply into_germ (into_gauge C hf h₁ h₂)
  filter_upwards [hc.eventually ((A.c l).open_source.eventually_mem hl)] with y hy
  exact congrArg C.ρ ((A.c l).left_inv hy).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
