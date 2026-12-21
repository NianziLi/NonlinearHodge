import NonlinearBKNMorphism.Analysis.ChernLu.ContractibleToledo
import NonlinearBKNMorphism.Analysis.ChernLu.GeneralSchwarz

/-!
# Toledo numbers of the based path quotient

The same descended form is used for both signs. A smooth section with
antiholomorphic lift need not be holomorphic in the total space. In the
contractible case the projection is a homotopy equivalence and every
smooth section computes the same number.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.General.Representation

open Filter Bochner Schwarz NonlinearHodge.PaperGeometry
open MeasureTheory
open scoped Manifold Topology ContDiff

universe u

attribute [local instance] quotientUnderlying

variable {K : PointedBase.{u}} (L : Representation K)

abbrev SmoothSections := Sections.SmoothSection K.S.model L.Y.model (L.project (D K))

variable (g : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)

theorem descent_smooth (hg : ContMDiff 𝓘(ℝ,K.S.model) 𝓘(ℝ,L.Y.model) ∞ g.val) :
    ContMDiff 𝓘(ℝ,K.S.model) 𝓘(ℝ,K.S.model × L.Y.model) ∞ ((suspension L).descend g).val := by
  let A := suspension L
  let C := holCharts L
  intro s
  obtain ⟨p,rfl⟩ := A.onto s
  have hb : ContMDiffAt 𝓘(ℝ,K.S.model) 𝓘(ℝ,K.S.model) ∞ (C.branch p) (A.π p) :=
    (D K).local_smooth p
  have h := hb.prodMk ((hg _).comp (A.π p) hb)
  apply ((L.point_smooth (D K) _).comp _ h).congr_of_eventuallyEq
  filter_upwards [C.right p] with t ht
  exact (congrArg (A.descend g).val ht.symm).trans (A.descend_apply g _)

def descended (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
    ∀ p, Anti.At K.S.model L.Y.model g.val p) : SmoothSections L :=
  ⟨((suspension L).descend g).val,descent_smooth L g (by
    rcases hg with h | h
    · exact fun _ => smooth_of_germ (Filter.Eventually.of_forall h)
    · exact Anti.smooth h),((suspension L).descend g).property⟩

theorem lift_descended (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
    ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    (suspension L).lift ⟨(descended L g hg).map,(descended L g hg).right⟩ = g :=
  (suspension L).sectionEquiv.right_inv g

local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model

include L in
/-- For a contractible target the homotopy equivalence is realized by
the actual projection. Its inverse is a continuous section. -/
theorem homotopy_equivalence [CompactSpace K.S.carrier] [ContractibleSpace L.Y.carrier] :
    ∃ e : ContinuousMap.HomotopyEquiv (L.Space (D K)) K.S.carrier,
      e.toFun = ⟨L.project (D K), L.continuous_project (D K)⟩ ∧
      ∀ s, L.project (D K) (e.invFun s) = s :=
  (suspension L).contractible_equivalence (holCharts L) (L.continuous_project (D K))

variable (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)

include hη hp hd in
theorem quotient_closed :
    Subfibrations.ClosedTwo (totalForm (suspension L) η (B := K.S.model) (V := L.Y.model)) :=
  total_closed (suspension L) (ProductLift.connection (suspension L) (holCharts L)
    (L.project_smooth (D K))) (holCharts L) η hη (isometric L hp) hd

variable [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]
    [CompactSpace K.S.carrier] (hn : Module.finrank ℂ K.S.model = 1)

/-- The original section, with the original fiber orientation. -/
def number (u : SmoothSections L) := Anti.toledo (suspension L) u Ω hΩ η

variable {genus : ℕ}
    (hvol : (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (genus - 1))
    (hb : cotangentBound Ω hΩ (-1))

include hp hd hn hη hvol hb in
theorem number_bounds (u : SmoothSections L) {κ : ℝ} (hk : 0 < κ) (hc : sectionalBound η hη κ) :
    let φ := ((suspension L).lift ⟨u.map,u.right⟩).val
    (MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ →
      0 ≤ number L Ω hΩ η u ∧ number L Ω hΩ η u ≤ (genus - 1) / κ) ∧
    ((∀ p, Anti.At K.S.model L.Y.model φ p) →
      -((genus - 1 : ℝ) / κ) ≤ number L Ω hΩ η u ∧ number L Ω hΩ η u ≤ 0) :=
  Anti.signed_milnor_wood (suspension L) (holCharts L) u Ω hΩ η hη hn hb hk hc
    (isometric L hp) hvol (L.project_smooth (D K)) hd

include hp hd hn hη hvol hb in
/-- Corollary 3.23 for holomorphic sections, including flat sections. -/
theorem holomorphic_bound (u : SectionsOf L) {κ : ℝ} (hk : 0 < κ)
    (hc : sectionalBound η hη κ) :
    0 ≤ number L Ω hΩ η u.val ∧ number L Ω hΩ η u.val ≤ (genus - 1) / κ :=
  (number_bounds L Ω hΩ η hη hp hd hn hvol hb u.val hk hc).1
    ((suspension L).holomorphicEquiv (holCharts L) u).val.holomorphic

include hp hd hn hη hvol hb in
/-- The two signed estimates directly on smooth descents of equivariant
maps. The same number occurs in the two implications. -/
theorem descended_bounds {κ : ℝ} (hk : 0 < κ) (hc : sectionalBound η hη κ)
    (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    let τ := number L Ω hΩ η (descended L g hg)
    (MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val →
      0 ≤ τ ∧ τ ≤ (genus - 1) / κ) ∧
    ((∀ p, Anti.At K.S.model L.Y.model g.val p) →
      -((genus - 1 : ℝ) / κ) ≤ τ ∧ τ ≤ 0) := by
  have h := number_bounds L Ω hΩ η hη hp hd hn hvol hb (descended L g hg) hk hc
  rw [lift_descended] at h
  exact h

variable [ContractibleSpace L.Y.carrier]

include hp hd hn hη in
theorem number_eq_of_contractible (u v : SmoothSections L) :
    number L Ω hΩ η u = number L Ω hΩ η v :=
  Anti.toledo_eq_of_contractible (suspension L) (holCharts L) (L.project_smooth (D K))
    Ω hΩ η hη (isometric L hp) hd hn u v

include hp hd hn hη hvol hb in
/-- The common value is bounded as soon as a holomorphic or antiholomorphic
equivariant map exists and the indicated curvature bounds hold. -/
theorem toledo_of_contractible
    {r : ℝ} (hr : 0 < r) (hc : sectionalBound η hη (1 / (2 * r)))
    (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    ∃! τ : ℝ, (∀ v, number L Ω hΩ η v = τ) ∧ |τ| ≤ r * (2 * genus - 2) := by
  let u := descended L g hg
  refine ⟨number L Ω hΩ η u,
    ⟨fun v => number_eq_of_contractible L Ω hΩ η hη hp hd hn v u,?_⟩,fun _ h => (h.1 u).symm⟩
  have hs : let φ := ((suspension L).lift ⟨u.map,u.right⟩).val
      MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ ∨
      ∀ p, Anti.At K.S.model L.Y.model φ p := by
    unfold u
    rw [lift_descended L g hg]
    exact hg
  exact Anti.rank_bound (suspension L) (holCharts L) u Ω hΩ η hη hn hb
    (isometric L hp) hvol (L.project_smooth (D K)) hd hr hc hs

end NonlinearBKNMorphism.ChernLu.Normal.General.Representation
