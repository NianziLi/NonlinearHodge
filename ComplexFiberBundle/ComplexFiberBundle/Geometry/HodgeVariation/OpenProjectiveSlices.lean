import ComplexFiberBundle.Geometry.HodgeVariation.OpenProjectiveChart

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

namespace OpenFamily

variable {U : Set S} (oU : IsOpen U) (s : ↥U) (hn : ∀ t, Nonempty (CurveFiber f t))

/-- Restrict a slice in the parameter direction only. -/
def slice (a : Slice (locus f (A.localChart s.val).e (A.localChart s.val).j)) :
    Slice (locus (openProjection f U) (chart A oU s) (embedding A s)) where
  U := a.U ∩ Prod.fst ⁻¹' (chart A oU s).target
  op := a.op.inter ((chart A oU s).open_target.preimage continuous_fst)
  g := a.g
  k := a.k
  cg := a.cg.mono inter_subset_left
  ck := fun q h => a.ck q h.1
  lands := fun q h => (locus_iff A oU s _).mpr ⟨a.lands q h.1,h.2⟩
  left := fun q h => a.left q h.1
  around := by
    intro q h
    filter_upwards [a.around q h.1] with y hy
    intro hm
    obtain ⟨hy₀,hy₁⟩ := (locus_iff A oU s y).mp hm
    exact ⟨⟨(hy hy₀).1,hy₁⟩,(hy hy₀).2⟩

theorem slice_rep (a : Slice (locus f (A.localChart s.val).e (A.localChart s.val).j)) {b : Base (A.baseDimension s.val)}
    {p : Mat (A.projectiveDimension s.val)} :
    (slice A oU s a).Rep b p ↔ a.Rep b p ∧ b ∈ (chart A oU s).target :=
  ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

/-- Projective closedness is relative to the new open target. -/
theorem restricted_closed :
    IsClosed {q : Base (A.baseDimension s.val) × Mat (A.projectiveDimension s.val) |
      q.1 ∈ (chart A oU s).target →
      q ∈ locus (openProjection f U) (chart A oU s) (embedding A s)} := by
  have eq : {q : Base (A.baseDimension s.val) × Mat (A.projectiveDimension s.val) |
      q.1 ∈ (chart A oU s).target →
      q ∈ locus (openProjection f U) (chart A oU s) (embedding A s)} =
      {q | q.1 ∈ (A.localChart s.val).e.target → q ∈ locus f (A.localChart s.val).e (A.localChart s.val).j} ∪
        (Prod.fst ⁻¹' (chart A oU s).target)ᶜ := by
    ext q
    constructor
    · intro h
      by_cases hq : q.1 ∈ (chart A oU s).target
      · exact Or.inl (fun _ => ((locus_iff A oU s q).mp (h hq)).1)
      · exact Or.inr hq
    · rintro (h|h) hq
      · exact (locus_iff A oU s q).mpr ⟨h hq.1,hq⟩
      · exact (h hq).elim
  rw [eq]
  exact (A.localChart s.val).closed.union ((chart A oU s).open_target.preimage continuous_fst).isClosed_compl

def presentation : Presentation (openProjection f U) s
    (A.baseDimension s.val) (A.projectiveDimension s.val) where
  e := chart A oU s
  mem := (A.localChart s.val).mem
  center := (A.localChart s.val).center
  j := embedding A s
  decode := decode A s hn
  continuous_j := (A.localChart s.val).continuous_j.comp continuous_subtype_val.continuousOn (fun _ h => h)
  continuous_decode := by
    apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact ((A.localChart s.val).continuous_decode.mono (fun q h => ((locus_iff A oU s q).mp h).1)).congr
      (fun _ h => decode_val A oU s hn h)
  recover := by
    intro y hy
    apply Subtype.ext
    exact (decode_val A oU s hn (q := ((A.localChart s.val).e (f y.val),(A.localChart s.val).j y.val))
      ⟨y,hy,rfl,rfl⟩).trans ((A.localChart s.val).recover _ hy)
  projective := fun y hy => (A.localChart s.val).projective y.val hy
  closed := restricted_closed A oU s
  charts := slice A oU s '' (A.localChart s.val).charts
  cover := by
    intro b p hp
    obtain ⟨h₀,h₁⟩ := (locus_iff A oU s _).mp hp
    obtain ⟨a,ha,h⟩ := (A.localChart s.val).cover b p h₀
    exact ⟨slice A oU s a,⟨a,ha,rfl⟩,(slice_rep A oU s a).mpr ⟨h,h₁⟩⟩
  holomorphic := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨i,j,hc,hd⟩ := (A.localChart s.val).holomorphic a ha
    exact ⟨i,j,fun q h => hc q h.1,fun k => (hd k).mono (fun _ h => h.1)⟩

end OpenFamily

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
