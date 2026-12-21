import NonlinearBKNMorphism.Geometry.Subfibrations.ProperBundleLocal
import NonlinearBKNMorphism.Geometry.Subfibrations.ProperBundleGlue

/-!
# Ehresmann local triviality for proper submersions in projection charts

The central fiber carries its induced complex structure. The
trivialization is real smooth and restricts to the identity on that fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ProperBundle

open Filter Set Topology Coupling.Global
open scoped Manifold ContDiff

variable {B W T S : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ W]
  [TopologicalSpace T] [T2Space T] [ChartedSpace (B × W) T]
  [IsManifold 𝓘(ℝ,B × W) ∞ T]
  [TopologicalSpace S] [T2Space S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
  {f : T → S} {s : S} (C : FiberCoordinates B W f s)

local notation "Y" => {x : T // f x = s}
local notation "I" => 𝓘(ℝ,B × W)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,W)

theorem proper (hp : IsProperMap f) (hs : ∃ x, f x = s) :
    letI := C.charts
    ∃ (U : Set S) (e : OpenPartialHomeomorph T (S × Y)),
      IsOpen U ∧ s ∈ U ∧ e.source = f ⁻¹' U ∧ e.target = U ×ˢ univ ∧
      (∀ x ∈ e.source, (e x).1 = f x) ∧
      (∀ x : Y, e x.val = (s,x)) ∧
      ContMDiffOn I J ∞ e e.source ∧ ContMDiffOn J I ∞ e.symm e.target := by
  classical
  let _ := C.charts
  let _ : ChartedSpace (B × W) (S × Y) := prodChartedSpace B S W Y
  obtain ⟨z,hz⟩ := hs
  let _ : Nonempty T := ⟨z⟩
  have hk := hp.isCompact_preimage (isCompact_singleton (x := s))
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hk
  obtain ⟨A,hA⟩ := retract C hk
  let R : T → Y := fun x => if h : f (A.act x) = s then ⟨A.act x,h⟩ else ⟨z,hz⟩
  have hR (x) (hx : f x = s) : ∀ᶠ y in 𝓝 x, (R y).val = A.act y := by
    filter_upwards [hA x hx] with y hy
    simp only [R,dite_eq_left (show f (A.act y) = s from hy)]
  let H (x : T) := (f x,R x)
  have he (x : Y) : H x.val = (s,x) :=
    Prod.ext x.property (Subtype.ext ((hR _ x.property).self_of_nhds.trans (A.fix _ x.property)))
  have hi : InjOn H (f ⁻¹' {s}) := by
    intro x hx y hy h
    have hz' := (he ⟨x,hx⟩).symm.trans (h.trans (he ⟨y,hy⟩))
    exact congrArg Subtype.val (congrArg Prod.snd hz')
  obtain ⟨U,e,ho,hu,hd,ht,hq,ha,hb⟩ :=
    glue hp s H (fun _ => rfl) hi (fun y => ⟨y.val,y.property,he y⟩)
      (fun x hx => product_local C A R hR ⟨x,hx⟩)
  refine ⟨U,e,ho,hu,hd,ht,fun x hx => congrArg Prod.fst (hq x hx),?_,?_,?_⟩
  · intro x
    have hm : x.val ∈ e.source := by rw [hd,mem_preimage,x.property]; exact hu
    exact (hq _ hm).trans (he x)
  · rwa [← modelWithCornersSelf_prod]
  · rwa [← modelWithCornersSelf_prod]

end NonlinearBKNMorphism.Subfibrations.ProperBundle

