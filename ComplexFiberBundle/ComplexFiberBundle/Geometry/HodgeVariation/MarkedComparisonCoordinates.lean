import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDeRhamCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedGaussManin

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}



/-- An actual pair of marked comparison charts near a Dolbeault
point. The second chart is the holomorphic fixed-fiber level chart
in the ambient de Rham quotient. -/
structure MarkedPair (H : D ≃ Part L A U) (plots : Plots D)
    (p : D → S) (N : MarkedNeighborhood A s) (x : D) where
  C : GeometricChart plots
  a : C.D.Pts
  point : C.c a = x
  B : QuotientChart L (curveCoordinates A)
  b : B.D.Pts
  k : ProductGerm H (flatProduct N L).product C a B b (p x)
  g : ProductGerm.FiberCoordinates B s b
  R : Coord C.D.dim → Coord C.D.dim
  reset : k.Retracts R
  fixed : ∀ (t : S) (M : MarkedNeighborhood A t) (hx : (H x).val.val.1 ∈ M.domain),
    ∀ᶠ z in 𝓝 a.val, ∃ (u v : C.D.Pts)
      (hv : (H (C.c v)).val.val.1 ∈ M.domain),
      u.val = z ∧ v.val = R z ∧ p (C.c v) = p (C.c u) ∧
      markedClass M (H (C.c v)).val hv = markedClass M (H x).val hx

theorem marked_pair [T2Space G] [ConnectedSpace G]
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) {p : D → S}
    (h : Isomonodromy H plots p) (x : D) (hx : p x ∈ N.domain) :
    Nonempty (MarkedPair H plots p N x) := by
  obtain ⟨C,a,B,b,k,R,e,hr,_,_,hh⟩ := h s N x hx
  obtain ⟨g⟩ := k.has_fiber_coordinates genus hsemi
  exact ⟨⟨C,a,e,B,b,k,g,R,hr,hh⟩⟩

namespace MarkedPair
variable {N} {p : D → S} {x : D} (m : MarkedPair H plots p N x)

def valueAt (z : Coord m.C.D.dim) : Coord m.g.n := m.g.inv (m.k.Z z).2

theorem value_zero : m.valueAt m.a.val = 0 := by
  unfold valueAt
  rw [m.k.zero]
  exact (congrArg m.g.inv m.g.center.symm).trans m.g.inverse.self_of_nhds

theorem value_tendsto : Tendsto m.valueAt (𝓝 m.a.val) (𝓝 0) := by
  have hg : ContinuousAt m.g.inv (m.k.Z m.a.val).2 := by
    rw [m.k.zero]
    exact m.g.hi.continuousAt
  rw [← m.value_zero]
  exact (hg.comp (f := fun t => (m.k.Z t).2) m.k.diff.continuousAt.snd).tendsto

/-- The coordinates obtained from the genuine family comparison
represent exactly the pulled-back marked flat class. -/
theorem value_reads :
    ∀ᶠ u in 𝓝 m.a, ∀ hu : (H (m.C.c u)).val.val.1 ∈ N.domain,
      m.g.value (m.valueAt u.val) = markedClass N (H (m.C.c u)).val hu := by
  have hb : Tendsto (fun z => (m.k.Z z).2) (𝓝 m.a.val) (𝓝 m.b.val) := by
    simpa only [m.k.zero] using m.k.diff.continuousAt.snd.tendsto
  have hi := m.B.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds m.g.onto
  have h := m.k.reads.and ((hb.eventually hi).and (m.value_tendsto.eventually m.g.value_spec))
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with u he
  intro hu
  obtain ⟨⟨v,w,hv,h₁,h₂,h₃⟩,⟨w',h₄,h₅⟩,t,ht,h₆,h₇⟩ := he
  have ev : v = u := Subtype.ext h₁
  subst v
  have ew : w' = w := Subtype.ext (h₅.trans (congrArg Prod.snd h₃))
  subst w'
  let y := ((flatProduct N L).τ ⟨(H (m.C.c u)).val,hu⟩).2
  have h₈ : (m.B.c w).1 = s := (congrArg (fun z => z.val.1) h₂).symm.trans y.property
  have h₉ : m.valueAt u.val = m.g.inv w.val := congrArg m.g.inv (congrArg Prod.snd h₃)
  have et : t = w := Subtype.ext (h₆.symm.trans
    ((congrArg m.g.ψ h₉).trans (h₄ h₈)))
  subst t
  rw [h₇,markedClass_eq]
  exact congrArg flatValue (Subtype.ext h₂.symm)

end MarkedPair
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
