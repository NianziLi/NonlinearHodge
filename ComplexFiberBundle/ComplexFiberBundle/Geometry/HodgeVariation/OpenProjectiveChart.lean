import ComplexFiberBundle.Geometry.HodgeVariation.CommonCurveCoordinates

noncomputable section
open Filter Topology Set
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open DeRhamCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {f : Y → S}
  (A : SmoothProjectiveCurves f)

def openProjection (f : Y → S) (U : Set S) (y : ↥(f ⁻¹' U)) : ↥U :=
  ⟨f y.val,y.property⟩

/-- Canonical identification with the original fiber. -/
def openFiber (f : Y → S) (U : Set S) (s : ↥U) :
    CurveFiber (openProjection f U) s ≃ₜ CurveFiber f s.val where
  toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun y := ⟨⟨y.val,by
    change f y.val ∈ U
    rw [y.property]
    exact s.property⟩,Subtype.ext y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun x : CurveFiber (openProjection f U) s => x.val.val)
    exact continuous_subtype_val.comp (continuous_subtype_val (p := fun x => openProjection f U x = s))
  continuous_invFun := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    exact continuous_subtype_val

omit [TopologicalSpace S] in
theorem open_nonempty (f : Y → S) (hn : ∀ t, Nonempty (CurveFiber f t)) (U : Set S) :
    ∀ s, Nonempty (CurveFiber (openProjection f U) s) :=
  fun s => (hn s.val).map (openFiber f U s).symm

open Classical
namespace OpenFamily

variable {U : Set S} (oU : IsOpen U) (s : ↥U)

def into {X : Type*} {V : Set X} (x : ↥V) (z : X) : ↥V :=
  if h : z ∈ V then ⟨z,h⟩ else x

theorem into_val {X : Type*} {V : Set X} (x : ↥V) {z : X} (hz : z ∈ V) :
    (into x z).val = z := by simp only [into,dite_eq_left hz]

/-- Restrict the base chart to an open set. -/
def chart : OpenPartialHomeomorph ↥U (Base (A.baseDimension s.val)) where
  toFun := (A.localChart s.val).e ∘ Subtype.val
  invFun := into s ∘ (A.localChart s.val).e.symm
  source := Subtype.val ⁻¹' (A.localChart s.val).e.source
  target := (A.localChart s.val).e.target ∩ (A.localChart s.val).e.symm ⁻¹' U
  map_source' := by
    intro y hy
    refine ⟨(A.localChart s.val).e.map_source hy,?_⟩
    change (A.localChart s.val).e.symm ((A.localChart s.val).e y.val) ∈ U
    rw [(A.localChart s.val).e.left_inv hy]
    exact y.property
  map_target' := by
    intro z hz
    change (into s ((A.localChart s.val).e.symm z)).val ∈ (A.localChart s.val).e.source
    rw [into_val s (z := (A.localChart s.val).e.symm z) hz.2]
    exact (A.localChart s.val).e.map_target hz.1
  left_inv' := by
    intro y hy
    apply Subtype.ext
    change (into s ((A.localChart s.val).e.symm ((A.localChart s.val).e y.val))).val = y.val
    rw [(A.localChart s.val).e.left_inv hy,into_val s y.property]
  right_inv' := by
    intro z hz
    change (A.localChart s.val).e (into s ((A.localChart s.val).e.symm z)).val = z
    rw [into_val s (z := (A.localChart s.val).e.symm z) hz.2,(A.localChart s.val).e.right_inv hz.1]
  open_source := (A.localChart s.val).e.open_source.preimage continuous_subtype_val
  open_target := (A.localChart s.val).e.symm.isOpen_inter_preimage oU
  continuousOn_toFun := (A.localChart s.val).e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)
  continuousOn_invFun := by
    apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact ((A.localChart s.val).e.symm.continuousOn.mono inter_subset_left).congr fun _ hz =>
      into_val s hz.2

theorem chart_symm {z : Base (A.baseDimension s.val)} (hz : z ∈ (chart A oU s).target) :
    ((chart A oU s).symm z).val = (A.localChart s.val).e.symm z :=
  into_val s hz.2

def embedding : ↥(f ⁻¹' U) → Mat (A.projectiveDimension s.val) :=
  (A.localChart s.val).j ∘ Subtype.val

theorem locus_iff (q : Base (A.baseDimension s.val) × Mat (A.projectiveDimension s.val)) :
    q ∈ locus (openProjection f U) (chart A oU s) (embedding A s) ↔
      q ∈ locus f (A.localChart s.val).e (A.localChart s.val).j ∧ q.1 ∈ (chart A oU s).target := by
  constructor
  · rintro ⟨y,hy,he,hj⟩
    exact ⟨⟨y.val,hy,he,hj⟩,he ▸ (chart A oU s).map_source hy⟩
  · rintro ⟨⟨y,hy,he,hj⟩,hz⟩
    have hu : f y ∈ U := by
      have h : (A.localChart s.val).e.symm q.1 ∈ U := hz.2
      rw [← he,(A.localChart s.val).e.left_inv hy] at h
      exact h
    exact ⟨⟨y,hu⟩,hy,he,hj⟩

variable (hn : ∀ t, Nonempty (CurveFiber f t))

def decode (q : Base (A.baseDimension s.val) × Mat (A.projectiveDimension s.val)) :
    ↥(f ⁻¹' U) :=
  into ⟨(hn s.val).some.val,by
    change f (hn s.val).some.val ∈ U
    rw [(hn s.val).some.property]
    exact s.property⟩ ((A.localChart s.val).decode q)

theorem decode_val {q : Base (A.baseDimension s.val) × Mat (A.projectiveDimension s.val)}
    (hq : q ∈ locus (openProjection f U) (chart A oU s) (embedding A s)) :
    (decode A s hn q).val = (A.localChart s.val).decode q := by
  apply into_val
  obtain ⟨y,hy,he,hj⟩ := hq
  rw [← show ((A.localChart s.val).e (f y.val),(A.localChart s.val).j y.val) = q from Prod.ext he hj,(A.localChart s.val).recover y.val hy]
  exact y.property

end OpenFamily

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
