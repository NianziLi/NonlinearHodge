import ComplexFiberBundle.Geometry.HodgeVariation.FrameSectionRegularity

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

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The coordinates of the original atlas give smooth curve coordinates
and a smooth ratio in the holomorphic frame. -/
theorem frameCoords_smooth (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u)
    (hj : CurveCompatible j D) (i : κ) (k : η) (g : G) (l : ι)
    (x : E) (hx : x ∈ (A.c l).target)
    (hi : A.π ((A.c l).symm x) ∈ (j.e i).source)
    (hk : U.ratio pr i ((A.c l).symm x) * g⁻¹ ∈ (H.c k).source) :
    ContDiffAt ℝ ∞ (U.frameCoords pr i k g ∘ (A.c l).symm) x := by
  let b := A.π ∘ (A.c l).symm
  let C := patch pr (b x)
  change b x ∈ (j.e i).source at hi
  have hb : Into D b x := into_projection pr (f := id) contDiffAt_id hx
  have hρ : Into H (C.ρ ∘ (A.c l).symm) x :=
    into_gauge C (f := id) contDiffAt_id hx C.mem
  have hz : ContDiffAt ℝ ∞ (j.e i ∘ b) x := curve_image_smooth hj hb hi
  have hs := U.frame_gauge_into hu C hz ((j.e i).map_source hi) (by
    change (j.e i).symm (j.e i (b x)) ∈ C.V
    rw [(j.e i).left_inv hi]
    exact C.mem)
  have hr : Into H (U.ratio pr i ∘ (A.c l).symm) x := by
    apply into_germ (Into.mul hc (Into.inv hc hs) hρ)
    filter_upwards [hb.1.eventually ((j.e i).open_source.eventually_mem hi),
      hb.1.eventually (C.op.eventually_mem C.mem)] with y hy hv
    exact U.ratio_local pr (p := (A.c l).symm y) (b := b x) hy hv
  have hg := Into.mul hc hr (into_fixed H x g⁻¹)
  exact hz.prodMk (hg.2 k hk)

include pr in
/-- In a fixed principal trivialization the inverse coordinates are
given by the product of the frame multiplier, the group coordinate
and the fixed right translation, in that order. -/
theorem framePoint_smooth (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u)
    (hj : CurveCompatible j D) (i : κ) (k : η) (g : G) (l : ι)
    (y : ℂ × Z) (hy : y ∈ (j.e i).target ×ˢ (H.c k).target)
    (hl : U.framePoint i k g y ∈ (A.c l).source) :
    ContDiffAt ℝ ∞ (A.c l ∘ U.framePoint i k g) y := by
  let b := (j.e i).symm ∘ (Prod.fst : ℂ × Z → ℂ)
  let C := patch pr (b y)
  let w := fun q : ℂ × Z => (H.c k).symm q.2 * g
  let a := fun q : ℂ × Z => C.ρ (U.σ i q.1) * w q
  have hb : Into D b y := curve_preimage_smooth hj (i := i) contDiffAt_fst hy.1
  have hs := U.frame_gauge_into hu C (i := i) (z := Prod.fst)
    (x := y) contDiffAt_fst hy.1 C.mem
  have hw : Into H w y :=
    Into.mul hc (into_inverse (j := k) (z := Prod.snd) contDiffAt_snd hy.2) (into_fixed H y g)
  have ha : Into H a y := Into.mul hc hs hw
  have he (q : ℂ × Z) (hi : q.1 ∈ (j.e i).target) (hv : b q ∈ C.V) :
      U.framePoint i k g q = A.R (a q) (C.σ (b q)) := by
    have hp : A.π (U.σ i q.1) = b q := (U.frame i _ hi).1.2.1
    have hσ := C.trivial (U.σ i q.1) (by rwa [hp])
    rw [hp] at hσ
    change A.R (w q) (U.σ i q.1) = A.R (C.ρ (U.σ i q.1) * w q) (C.σ (b q))
    rw [← pr.act (C.ρ (U.σ i q.1)) (w q) (C.σ (b q)),hσ]
  have hs' : A.R (a y) (C.σ (b y)) ∈ (A.c l).source := by
    rw [← he y hy.1 C.mem]
    exact hl
  apply (principal_product C hb ha C.mem hs').congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually ((j.e i).open_target.eventually_mem hy.1),
    hb.1.eventually (C.op.eventually_mem C.mem)] with q hq hv
  exact congrArg (A.c l) (he q hq hv)

/-- The real principal atlas and the translated holomorphic frame
coordinates have smooth changes of charts in both directions. -/
theorem smoothFrameEquivalence (hc : ComplexSemisimple H e)
    (hu : fixedPair A H e F u) (hj : CurveCompatible j D)
    (i : κ) (k : η) (g : G) (l : ι) :
    (∀ x ∈ (A.c l).target, A.π ((A.c l).symm x) ∈ (j.e i).source →
      U.ratio pr i ((A.c l).symm x) * g⁻¹ ∈ (H.c k).source →
      ContDiffAt ℝ ∞ (U.frameCoords pr i k g ∘ (A.c l).symm) x) ∧
    (∀ y ∈ (j.e i).target ×ˢ (H.c k).target, U.framePoint i k g y ∈ (A.c l).source →
      ContDiffAt ℝ ∞ (A.c l ∘ U.framePoint i k g) y) :=
  ⟨U.frameCoords_smooth pr hc hu hj i k g l,U.framePoint_smooth pr hc hu hj i k g l⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
