import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHodgeTrivialization
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHiggsCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e) (s : S)


namespace ChangePlots
variable {V W : Type*} {r : Plots V} {t : Plots W} (a : V ≃ W)
    (ha : ∀ P q, r P q ↔ t P (fun z => a (q z)))

include ha in
theorem backward (P : Parameter) (q : P.Pts → W) : t P q ↔ r P (fun z => a.symm (q z)) := by
  rw [ha]
  simp only [a.apply_symm_apply]

def chart (ha : ∀ P q, r P q ↔ t P (fun z => a (q z))) (C : GeometricChart r) :
    GeometricChart t where
  D := C.D
  c x := a (C.c x)
  openD := C.openD
  inj := a.injective.comp C.inj
  open_iff U := by
    rw [← C.open_iff]
    constructor
    · intro h P q hq
      have he : q ⁻¹' (C.c '' U) = (fun z => a (q z)) ⁻¹' ((fun x => a (C.c x)) '' U) := by
        ext z
        simp only [mem_preimage,mem_image,a.injective.eq_iff]
      rw [he]
      exact h P _ ((ha P q).mp hq)
    intro h P q hq
    have he : q ⁻¹' ((fun x => a (C.c x)) '' U) = (fun z => a.symm (q z)) ⁻¹' (C.c '' U) := by
      ext z
      simp only [mem_preimage,mem_image,a.eq_symm_apply]
    rw [he]
    exact h P _ ((backward a ha P q).mp hq)
  read P q h := C.read P q ((ha P _).mpr h)
  descend := by
    intro P E _ _ _ u hu Q k hk q hq
    exact C.descend P E (fun x z => u x (a z))
      (fun R l hl b hb => hu R l hl _ ((ha R b).mp hb)) Q k hk q hq

include ha in
theorem cover (h : ∀ z, ∃ C : GeometricChart r, z ∈ range C.c) :
    ∀ z, ∃ C : GeometricChart t, z ∈ range C.c := by
  intro z
  obtain ⟨C,x,hx⟩ := h (a.symm z)
  exact ⟨chart a ha C,x,a.eq_symm_apply.mp hx⟩

variable {A L} (p : W → S)
omit [T2Space G] [ConnectedSpace G] in
include ha in
theorem sections (h : HolomorphicSections A r (p ∘ a)) : HolomorphicSections A t p := by
  intro w
  obtain ⟨x,rfl⟩ := a.surjective w
  obtain ⟨U,hU,hx,b,he,hb,hq⟩ := h x
  refine ⟨U,hU,hx,a ∘ b,congrArg a he,hb,?_⟩
  intro P q hq'
  exact (hq P q hq').mapWith (fun _ z => a z)
    (fun Q _ _ b hb => (ha Q b).mp hb)

def fiber (s : S) : {z : V // (p ∘ a) z = s} ≃ {w : W // p w = s} :=
  a.subtypeEquiv (fun _ => Iff.rfl)

omit [T2Space G] [ConnectedSpace G] in
include ha in
theorem fixed (s : S) (H : {z : W // p z = s} ≃ FiberSpace L (curveCoordinates A) s)
    (h : FixedRegular (p ∘ a) r s ((fiber a p s).trans H)) : FixedRegular p t s H := by
  intro C B x y hx hy
  let E := chart a.symm (backward a ha) C
  have he (x : C.D.Pts) : a (E.c x) = C.c x := a.apply_symm_apply _
  have hπ (x : C.D.Pts) (hx : p (C.c x) = s) : (p ∘ a) (E.c x) = s :=
    (congrArg p (he x)).trans hx
  have hh (x : C.D.Pts) (hx : p (C.c x) = s) :
      ((fiber a p s).trans H) ⟨E.c x,hπ x hx⟩ = H ⟨C.c x,hx⟩ :=
    congrArg H (Subtype.ext (he x))
  obtain ⟨F,G,hF,hG,ef,eg⟩ := h E B x y (hπ x hx) ((congrArg Subtype.val (hh x hx)).trans hy)
  refine ⟨F,G,hF.mono ?_,hG,?_,?_⟩
  · rintro z ⟨u,hu,hz⟩
    exact ⟨u,hu,hπ u hz⟩
  · filter_upwards [ef] with z hz
    intro h
    obtain ⟨v,hv,ev⟩ := hz (hπ z h)
    exact ⟨v,hv,(congrArg Subtype.val (hh z h)).symm.trans ev⟩
  filter_upwards [eg] with z hz
  intro h
  obtain ⟨u,hu,eu⟩ := hz h
  refine ⟨u,hu,?_⟩
  have eq : a.symm (H.symm ⟨chartPoint B z,h⟩).val = E.c u := eu
  exact a.symm.injective eq

end ChangePlots

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
