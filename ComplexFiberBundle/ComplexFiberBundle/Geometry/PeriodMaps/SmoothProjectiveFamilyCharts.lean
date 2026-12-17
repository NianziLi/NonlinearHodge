import ComplexFiberBundle.Geometry.PeriodMaps.CechScalarExtensionProductCharts
import ComplexFiberBundle.Geometry.PeriodMaps.GenusFreeRadialMarking
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff InnerProductSpace BigOperators
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    {f : X → S} {s : S} {d n : ℕ}

variable (P : Presentation f s d n)

theorem fiberMem (v : Mat n) :
    (0,v) ∈ locus f P.e P.j ↔ ∃ x, f x = s ∧ P.j x = v := by
  constructor
  · rintro ⟨x,hx,he,hj⟩
    change P.e (f x) = 0 at he
    have h := congrArg P.e.symm (he.trans P.center.symm)
    rw [P.e.left_inv hx,P.e.left_inv P.mem] at h
    exact ⟨x,h,hj⟩
  · rintro ⟨x,hx,hj⟩
    exact ⟨x,by rw [hx]; exact P.mem, (congrArg P.e hx).trans P.center,hj⟩

def centerImage : Set (Mat n) := {v | (0,v) ∈ locus f P.e P.j}

theorem center_compact : IsCompact (centerImage P) := by
  have h0 : (0 : Base d) ∈ P.e.target := by rw [← P.center]; exact P.e.map_source P.mem
  have hc : IsClosed (centerImage P) := by
    have he : centerImage P = (fun v : Mat n => ((0 : Base d),v)) ⁻¹'
        {q : Base d × Mat n | q.1 ∈ P.e.target → q ∈ locus f P.e P.j} := by
      ext v
      exact ⟨fun h _ => h,fun h => h h0⟩
    rw [he]
    exact P.closed.preimage (continuous_const.prodMk continuous_id)
  refine (isCompact_sphere (0 : Mat n) 1).of_isClosed_subset hc ?_
  intro v hv
  obtain ⟨x,hx,rfl⟩ := (fiberMem P v).mp hv
  rw [Metric.mem_sphere,dist_zero_right]
  exact (P.projective x (by rw [hx]; exact P.mem)).1

def centerHomeo : CurveFiber f s ≃ₜ ↥(centerImage P) where
  toFun x := ⟨P.j x.val,(fiberMem P _).mpr ⟨x.val,x.property,rfl⟩⟩
  invFun v := ⟨P.decode (0,v.val),by
    obtain ⟨x,hx,hj⟩ := (fiberMem P _).mp v.property
    rw [← hj,← (congrArg P.e hx).trans P.center,P.recover]
    · exact hx
    · rw [hx]; exact P.mem⟩
  left_inv x := by
    apply Subtype.ext
    change P.decode (0,P.j x.val) = x.val
    rw [← (congrArg P.e x.property).trans P.center,P.recover]
    rw [x.property]; exact P.mem
  right_inv v := by
    apply Subtype.ext
    change P.j (P.decode (0,v.val)) = v.val
    obtain ⟨x,hx,hj⟩ := (fiberMem P _).mp v.property
    rw [← hj,← (congrArg P.e hx).trans P.center,P.recover]
    rw [hx]; exact P.mem
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact P.continuous_j.comp_continuous continuous_subtype_val
      (fun x => show f x.val ∈ P.e.source by rw [x.property]; exact P.mem)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact P.continuous_decode.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun v => v.property)

theorem compact_regular (family : SmoothProjectiveCurves f) (u : S) :
    CompactSpace (CurveFiber f u) ∧ RegularSpace (CurveFiber f u) := by
  let p := family.localChart u
  letI : CompactSpace ↥(centerImage p) := isCompact_iff_compactSpace.mp (center_compact p)
  exact ⟨(centerHomeo p).symm.compactSpace, (centerHomeo p).isEmbedding.regularSpace⟩

theorem viaProjector {Z : Type*} [TopologicalSpace Z] (k : Z → X)
    (hk : ∀ z, f (k z) ∈ P.e.source)
    (h₁ : Continuous (fun z => f (k z))) (h₂ : Continuous (fun z => P.j (k z))) :
    Continuous k := by
  have he := P.e.continuousOn.comp_continuous h₁ hk
  have hd := P.continuous_decode.comp_continuous (he.prodMk h₂)
    (fun z => show (P.e (f (k z)),P.j (k z)) ∈ locus f P.e P.j from ⟨k z,hk z,rfl,rfl⟩)
  exact hd.congr (fun z => P.recover _ (hk z))

theorem chartContinuous (hf : Continuous f) {r : ℝ} (hs : s ∈ P.neighborhood r)
    (T : ProductChart P.charts r)
    (F : (↥(P.neighborhood r) × CurveFiber f s) ≃ {y : X // f y ∈ P.neighborhood r})
    (hF : P.Realizes hs T F) : Continuous F ∧ Continuous F.symm := by
  obtain ⟨h₁,_,h₃,h₄,h₅⟩ := hF
  let U := P.neighborhood r
  let Y := {y : X // f y ∈ U}
  let Z := ↥U × CurveFiber f s
  constructor
  · apply Continuous.subtype_mk
    apply viaProjector P (fun z => (F z).val) (fun z => (F z).property.1)
    · simp_rw [h₁]
      exact continuous_subtype_val.comp continuous_fst
    · simp_rw [h₃]
      have hc : Continuous (fun z : Z => P.e z.1.val) :=
        P.e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
          (fun z => z.1.property.1)
      have hj : Continuous (fun z : Z => P.j z.2.val) :=
        P.continuous_j.comp_continuous (continuous_subtype_val.comp continuous_snd)
          (fun z => show f z.2.val ∈ P.e.source by rw [z.2.property]; exact P.mem)
      exact T.smooth.continuousOn.comp_continuous (hc.prodMk hj)
        (fun z => ⟨z.1.property.2,(fiberMem P _).mpr ⟨z.2.val,z.2.property,rfl⟩⟩)
  · refine Continuous.prodMk (f := fun y : Y => (F.symm y).1)
      (g := fun y : Y => (F.symm y).2) ?_ ?_
    · apply Continuous.subtype_mk
      simp_rw [h₄]
      exact hf.comp continuous_subtype_val
    · apply Continuous.subtype_mk
      apply viaProjector P (fun y => (F.symm y).2.val) (fun y => by
        rw [(F.symm y).2.property]; exact P.mem)
      · exact continuous_const.congr (fun y => (F.symm y).2.property.symm)
      · simp_rw [h₅]
        have hc : Continuous (fun y : Y => P.e (f y.val)) :=
          P.e.continuousOn.comp_continuous (hf.comp continuous_subtype_val)
            (fun y => y.property.1)
        have hj : Continuous (fun y : Y => P.j y.val) :=
          P.continuous_j.comp_continuous continuous_subtype_val (fun y => y.property.1)
        exact T.inverseSmooth.continuousOn.comp_continuous (hc.prodMk hj)
          (fun y => ⟨y.property.2,y.val,y.property.1,rfl,rfl⟩)

/-- Compact regular fibers and a local product, with no restriction on genus. -/
theorem smoothProjectiveFamilyChart (family : SmoothProjectiveCurves f)
    (u : S) :
    CompactSpace (CurveFiber f u) ∧ RegularSpace (CurveFiber f u) ∧
      ∃ b : FamilyChart f u (CurveFiber f u), ∀ x, (b.fiber x).val = x.val := by
  obtain ⟨r,_,_,ho,hs,T,F,hF⟩ :=
    smoothRadialAnyGenus f family u
  obtain ⟨hc,hd⟩ := chartContinuous (family.localChart u) family.continuous hs T F hF
  have h := compact_regular family u
  exact ⟨h.1,h.2,⟨_,ho,hs,⟨F.symm,hd,hc⟩,hF.2.2.2.1⟩,hF.2.1⟩

end ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts
end
