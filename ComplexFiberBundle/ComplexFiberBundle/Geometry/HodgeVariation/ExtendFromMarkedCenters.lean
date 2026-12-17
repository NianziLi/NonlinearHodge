import ComplexFiberBundle.Geometry.HodgeVariation.ComposeTotalExtensions
import ComplexFiberBundle.Geometry.HodgeVariation.OpenHolomorphicInverse
import ComplexFiberBundle.Geometry.HodgeVariation.ReverseTotalExtension

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  {P Q R : Patch.{u,v} V o} [ChartedSpace L P.X] [ChartedSpace L Q.X] [ChartedSpace L R.X]
  {x : P.D} {y : Q.D} {z : R.D} {f : Fiber P.p x ≃ₜ Fiber Q.p y} {g : Fiber Q.p y ≃ₜ Fiber R.p z}


open ComplexFiberBundle.Analysis.ComplexAnalysis

variable [FiniteDimensional ℂ V] [CompactSpace S] [T2Space S] {g₀ : ℕ}

theorem inverse_between_patches (hg : HasGenus S g₀) (h2 : 2 ≤ g₀)
    (H : TotalExtension V V L L o P.m Q.m f) (hi : HasInverse H)
    (hp : ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 Q.p) :
    Nonempty (TotalExtension V V L L o Q.m P.m f.symm) := by
  have ha : ∀ᶠ b in 𝓝 x, ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 H.E.base b :=
    Filter.eventually_of_mem (H.E.U.isOpen.mem_nhds H.E.mem) H.E.analytic
  obtain ⟨r,hr,hr'⟩ := open_holomorphic_inverse ha (total_locally_injective hg h2 H)
  rw [H.E.center] at hr
  have ry := hr'.self_of_nhds
  rw [H.E.center] at ry
  exact reverse_total H hi hp Q.cont r ry (hr.mono fun _ h => h.1)
    ((eventually_eventually_nhds.mpr (hr.mono fun _ h => h.1)).mono
      fun _ h => open_holomorphic_real_smooth h) (hr.mono fun _ h => h.2)

variable {ι : Type*} (F : ι → Patch.{u,v} V o) [∀ i, ChartedSpace L (F i).X]

/-- Only complex curves equipped with a smooth, orientation-preserving
marking need to occur at centers. The identifying maps need not respect
that marking. -/
def DirectCenters (F : ι → Patch.{u,v} V o) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] [CompactSpace X] [T2Space X],
    ComplexAtlas X → ∀ m : S ≃ₜ X, DirectMark o m →
      ∃ i, ∃ f : X ≃ₜ Fiber (F i).p (F i).center, HolomorphicMap f ∧ HolomorphicMap f.symm

/-- Analytic comparison is required only into a disk family at its central fiber. -/
def CentralExtensions (L : Type*) [NormedAddCommGroup L] [NormedSpace ℂ L]
    (F : ι → Patch.{u,v} V o) [∀ i, ChartedSpace L (F i).X] : Prop :=
  ∀ i k x, ∀ f : Fiber (F i).p x ≃ₜ Fiber (F k).p (F k).center,
    HolomorphicMap f → HolomorphicMap f.symm →
      ∃ H : TotalExtension V V L L o (F i).m (F k).m f, HasInverse H

/-- Arbitrary fiber identifications extend by comparing both families to
one common center. Local injectivity comes from moving markings and the
orbit theorem. This suffices for a holomorphic inverse of the base map
because both patches have the same finite dimension. -/
theorem total_extends_from_centers (hg : HasGenus S g₀) (h2 : 2 ≤ g₀)
    (hc : DirectCenters F) (hind : CentralExtensions L F)
    (hp : ∀ i, ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (F i).p) :
    TotalExtends L F := by
  intro i j x y f hf hi
  let _ := ((F j).m y).compactSpace
  let _ := ((F j).m y).t2Space
  obtain ⟨k,g,hu,hv⟩ := hc _ ((F j).analytic y) ((F j).m y) ((F j).direct y)
  obtain ⟨H,_⟩ := hind i k x (f.trans g)
    (MarkedMaps.hol_trans hf hu) (MarkedMaps.hol_trans hv hi)
  obtain ⟨K,hK⟩ := hind j k y g hu hv
  obtain ⟨J⟩ := inverse_between_patches hg h2 K hK (hp k)
  have ha : ∀ᶠ b in 𝓝 x, ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 H.E.base b :=
    Filter.eventually_of_mem (H.E.U.isOpen.mem_nhds H.E.mem) H.E.analytic
  have ht := compose_total H J ((eventually_eventually_nhds.mpr ha).mono
    fun _ h => open_holomorphic_real_smooth h)
  have he : (f.trans g).trans g.symm = f := by
    ext b
    exact congrArg Subtype.val (g.symm_apply_apply (f b))
  rwa [he] at ht

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
