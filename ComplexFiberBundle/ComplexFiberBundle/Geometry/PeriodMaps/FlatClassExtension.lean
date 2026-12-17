import ComplexFiberBundle.Geometry.PeriodMaps.CurveCohomologyRank

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.Submersion
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
namespace RealPeriod.Cohomology

set_option maxHeartbeats 2700000

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {f : X → S} {s : S}

variable (hf : Continuous f) (b : FamilyChart f s (CurveFiber f s))

include hf in
/-- The second coordinate of the trivialization is continuous on the
inverse image of the base open. At a point of that open this also gives
a neighborhood statement on the ambient total space. -/
private theorem chart_eventually (x : ↥(f ⁻¹' b.U)) {R : CurveFiber f s → Prop}
    (hR : ∀ᶠ z in 𝓝 (b.chart x).2, R z) :
    ∀ᶠ y in 𝓝 x.val, ∃ hy : y ∈ f ⁻¹' b.U, R (b.chart ⟨y,hy⟩).2 := by
  rw [← (b.openSet.preimage hf).isOpenEmbedding_subtypeVal.map_nhds_eq x]
  apply eventually_map.mpr
  filter_upwards [b.chart.continuous.snd.continuousAt.eventually hR] with y hy
  exact ⟨y.property,hy⟩

private def flatPair (r : CurveFiber f s → CurveFiber f s → ℂ) (x y : X) : ℂ :=
  put b (fun i => put b (fun j => r i.2 j.2) y) x

private theorem flatPair_apply (r : CurveFiber f s → CurveFiber f s → ℂ)
    (x y : ↥(f ⁻¹' b.U)) :
    flatPair b r x.val y.val = r (b.chart x).2 (b.chart y).2 := by
  unfold flatPair put
  simp only [dite_eq_left (show f x.val ∈ b.U from x.property),
    dite_eq_left (show f y.val ∈ b.U from y.property)]

/-- Extend an actual complex cohomology representative from the middle
fiber by pullback along the second coordinate, with arbitrary ambient
values outside the chosen open set. -/
def flatExtension (p : Code (complexCoeff (CurveFiber f s)) ⊤) :
    Code (complexCoeff X) (preOpen hf ⟨b.U,b.openSet⟩) where
  rep := flatPair b p.rep
  lift x hx := by
    let a : ↥(f ⁻¹' b.U) := ⟨x,hx⟩
    obtain ⟨u,hu⟩ := p.lift (b.chart a).2 trivial
    refine ⟨put b (fun i => u i.2),?_⟩
    filter_upwards [chart_eventually hf b a hu] with y hy
    obtain ⟨hy,c,hc⟩ := hy
    refine ⟨c,?_⟩
    filter_upwards [chart_eventually hf b ⟨y,hy⟩ hc] with z hz
    obtain ⟨hz,e⟩ := hz
    rw [Pi.sub_apply,flatPair_apply b p.rep ⟨y,hy⟩ ⟨z,hz⟩]
    unfold put
    rw [dite_eq_left (show f z ∈ b.U from hz)]
    exact e

theorem flatExtension_rep (p : Code (complexCoeff (CurveFiber f s)) ⊤)
    (x y : ↥(f ⁻¹' b.U)) :
    (flatExtension hf b p).rep x.val y.val = p.rep (b.chart x).2 (b.chart y).2 :=
  flatPair_apply b p.rep x y

theorem flatExtension_fiber (p : Code (complexCoeff (CurveFiber f s)) ⊤)
    {t : S} (ht : t ∈ b.U) (x y : CurveFiber f t) :
    (flatExtension hf b p).rep x.val y.val =
      p.rep ((fiberTransport b ht).symm x) ((fiberTransport b ht).symm y) :=
  flatExtension_rep hf b p
    ⟨x.val,show f x.val ∈ b.U by rw [x.property]; exact ht⟩
    ⟨y.val,show f y.val ∈ b.U by rw [y.property]; exact ht⟩

theorem flatExtension_center (p : Code (complexCoeff (CurveFiber f s)) ⊤)
    (h : ∀ x, (b.fiber x).val = x.val) (x y : CurveFiber f s) :
    (flatExtension hf b p).rep x.val y.val = p.rep x y := by
  have hi (z : CurveFiber f s) : (fiberTransport b b.center).symm z = z :=
    (fiberTransport b b.center).symm_apply_eq.mpr (Subtype.ext (h z)).symm
  rw [flatExtension_fiber hf b p b.center x y,hi,hi]

/-- A locally constant value pulls back from a constant holomorphic
function of the base, without any choice of coordinates on X. -/
theorem flatToInv (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (hf : Continuous f) :
    MapsCoeff (complexCoeff X) (invCoeff f (analyticGerms E) (analyticCoordinates E))
      (AddMonoidHom.id ℂ) := by
  rintro x u ⟨c,hc⟩
  exact (invCoeff_analytic_iff E hf x _).mpr
    ⟨⊤,trivial,fun _ => c,contMDiffOn_const,hc.mono fun _ h => ⟨trivial,h⟩⟩

/-- Changing the representative by an ambient coboundary on the
fiber changes the extension by its pullback on the total space. -/
theorem flatExtension_modulo {p q : Code (complexCoeff (CurveFiber f s)) ⊤}
    (h : Modulo p q) : Modulo (flatExtension hf b p) (flatExtension hf b q) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨put b (fun i => u i.2),fun x hx => ?_⟩
  let a : ↥(f ⁻¹' b.U) := ⟨x,hx⟩
  obtain ⟨c,hc⟩ := hu (b.chart a).2 trivial
  refine ⟨c,?_⟩
  filter_upwards [chart_eventually hf b a hc] with y hy
  obtain ⟨hy,e⟩ := hy
  rw [Pi.sub_apply, Pi.sub_apply,flatExtension_rep hf b q ⟨x,hx⟩ ⟨y,hy⟩,
    flatExtension_rep hf b p ⟨x,hx⟩ ⟨y,hy⟩]
  unfold put
  rw [dite_eq_left (show f y ∈ b.U from hy)]
  exact e

/-- Extension on actual first cohomology classes. -/
def flatClass : TopOne (CurveFiber f s) →
    HOne (complexCoeff X) (preOpen hf ⟨b.U,b.openSet⟩) :=
  Quot.lift (fun p => clQ (flatExtension hf b p))
    (fun _ _ h => (eq_classes _ _).mpr (flatExtension_modulo hf b h))

variable {V : Opens S} {t : S}

/-- Restrict an ambient code to the actual fiber by the inclusion. -/
def flatRestrictCode (ht : t ∈ V) (q : Code (complexCoeff X) (preOpen hf V)) :
    Code (complexCoeff (CurveFiber f t)) ⊤ where
  rep x y := q.rep x.val y.val
  lift x _ := by
    have hx : x.val ∈ preOpen hf V := show f x.val ∈ V by rw [x.property]; exact ht
    obtain ⟨u,hu⟩ := q.lift x.val hx
    refine ⟨u ∘ Subtype.val,?_⟩
    filter_upwards [(continuous_subtype_val.continuousAt (x := x)).eventually hu] with y hy
    obtain ⟨a,ha⟩ := hy
    exact ⟨a,(continuous_subtype_val.continuousAt (x := y)).eventually ha⟩

def flatRestrict (ht : t ∈ V) :
    HOne (complexCoeff X) (preOpen hf V) → TopOne (CurveFiber f t) :=
  Quot.lift (fun q => cls _ (flatRestrictCode hf ht q)) (by
    rintro p q ⟨u,hu⟩
    refine (eq_classes _ _).mpr ⟨u ∘ Subtype.val,fun x _ => ?_⟩
    have hx : x.val ∈ preOpen hf V := show f x.val ∈ V by rw [x.property]; exact ht
    obtain ⟨c,hc⟩ := hu x.val hx
    exact ⟨c,(continuous_subtype_val.continuousAt (x := x)).eventually hc⟩)

/-- Restricting the extended class to a neighboring fiber gives exactly
transport of the original class by the product chart. -/
theorem flatClass_fiber (ht : t ∈ b.U) (u : TopOne (CurveFiber f s)) :
    flatRestrict hf (V := ⟨b.U,b.openSet⟩) ht (flatClass hf b u) =
      pull (fiberTransport b ht).symm (fiberTransport b ht).symm.continuous u := by
  obtain ⟨p,rfl⟩ := exists_code _ u
  apply cls_ext (complexCoeff (CurveFiber f t))
    (p := flatRestrictCode hf (V := ⟨b.U,b.openSet⟩) ht (flatExtension hf b p))
    (q := pullCode (fiberTransport b ht).symm (fiberTransport b ht).symm.continuous p)
  exact flatExtension_fiber hf b p ht

theorem flatClass_center (h : ∀ x, (b.fiber x).val = x.val)
    (u : TopOne (CurveFiber f s)) :
    flatRestrict hf (V := ⟨b.U,b.openSet⟩) b.center (flatClass hf b u) = u := by
  obtain ⟨p,rfl⟩ := exists_code _ u
  exact cls_ext _
    (p := flatRestrictCode hf (V := ⟨b.U,b.openSet⟩) b.center (flatExtension hf b p))
    (q := p) (flatExtension_center hf b p h)

/-- The same extension read with inverse-image holomorphic coefficients. -/
def flatInvExtension (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (hf : Continuous f) (b : FamilyChart f s (CurveFiber f s))
    (p : Code (complexCoeff (CurveFiber f s)) ⊤) :
    Code (invCoeff f (analyticGerms E) (analyticCoordinates E)) (preOpen hf ⟨b.U,b.openSet⟩) :=
  (flatToInv E hf).mapCode (flatExtension hf b p)

theorem flatInvExtension_rep (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (hf : Continuous f) (b : FamilyChart f s (CurveFiber f s))
    (p : Code (complexCoeff (CurveFiber f s)) ⊤) (x y : ↥(f ⁻¹' b.U)) :
    (flatInvExtension E hf b p).rep x.val y.val = p.rep (b.chart x).2 (b.chart y).2 :=
  flatExtension_rep hf b p x y

/-- Lift a basis of holomorphic cohomology to actual locally constant
complex representatives on a compact curve, including rank zero. -/
theorem exists_flat_basis (C : Type) [TopologicalSpace C] [ChartedSpace (Coord 1) C]
    [IsManifold 𝓘(ℂ, Coord 1) ∞ C] [CompactSpace C] [T2Space C] :
    ∃ (p : Fin (Module.finrank ℂ (HolOne 1 C)) → Code (complexCoeff C) ⊤)
      (B : Module.Basis (Fin (Module.finrank ℂ (HolOne 1 C))) ℂ (HolOne 1 C)),
      ∀ i, projection 1 C (cls _ (p i)) = B i := by
  obtain ⟨_,_,hfin,hs,_⟩ := curve_cohomology (C := C)
  let B := Module.finBasis ℂ (HolOne 1 C)
  choose v hv using fun i => hs (B i)
  choose p hp using fun i => exists_code (complexCoeff C) (v i)
  exact ⟨p, B, fun i => (congrArg (projection 1 C) (hp i)).trans (hv i)⟩

variable [ChartedSpace (Coord 1) (CurveFiber f s)]
    [IsManifold 𝓘(ℂ, Coord 1) ∞ (CurveFiber f s)] [CompactSpace (CurveFiber f s)]
    [T2Space (CurveFiber f s)]

/-- Choose flat classes on the whole inverse image of one trivializing
open. Their restrictions to the central fiber project to a basis, and
their restrictions to all the other fibers are the transported classes. -/
theorem extend_flat_basis (h : ∀ x, (b.fiber x).val = x.val) :
    ∃ (p : Fin (Module.finrank ℂ (HolOne 1 (CurveFiber f s))) →
        Code (complexCoeff (CurveFiber f s)) ⊤)
      (B : Module.Basis (Fin (Module.finrank ℂ (HolOne 1 (CurveFiber f s))))
        ℂ (HolOne 1 (CurveFiber f s))),
      (∀ i, projection 1 (CurveFiber f s) (cls _ (p i)) = B i) ∧
      (∀ i, projection 1 (CurveFiber f s)
        (flatRestrict hf (V := ⟨b.U,b.openSet⟩) b.center
          (clQ (flatExtension hf b (p i)))) = B i) ∧
      ∀ (t : S) (ht : t ∈ b.U) i,
        flatRestrict hf (V := ⟨b.U,b.openSet⟩) ht (clQ (flatExtension hf b (p i))) =
          pull (fiberTransport b ht).symm (fiberTransport b ht).symm.continuous
            (cls _ (p i)) := by
  obtain ⟨p,B,hB⟩ := exists_flat_basis (CurveFiber f s)
  refine ⟨p,B,hB,fun i => ?_,fun _ ht i => flatClass_fiber hf b ht (cls _ (p i))⟩
  exact (congrArg (projection 1 (CurveFiber f s)) (flatClass_center hf b h (cls _ (p i)))).trans
    (hB i)

end RealPeriod.Cohomology
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
