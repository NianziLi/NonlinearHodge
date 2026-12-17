import ComplexFiberBundle.Geometry.HodgeVariation.CentralAutomorphismExtension

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff Classical
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open DiskMotion DiskMotion.LocalDirections
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedGluing SurfaceMarking.MarkedOrbit
namespace ProductComparison

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι : Type} {D : CurveDisks X ι}



variable [T2Space X] [CompactSpace X] [Fintype ι]
  {P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1))}
  (E : P.cover.Embeddings) {g : ℕ}

set_option maxHeartbeats 2400000
theorem central_group
    (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (L : ((ι → DiskAlgebra) × (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ))
        ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
      ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k))) :
    ∃ (d : ↥(automorphisms X) → E.base → E.base)
      (p : ↥(automorphisms X) → E.base → X ≃ₜ X),
      CentralGroup (E.curveFamily (Homeomorph.refl X)) E.origin d p ∧
      (∀ k, p k E.origin = k.val) ∧
      ∀ k, ∀ᶠ u in 𝓝 E.origin, ∀ x, ContinuousAt
        (fun q : E.base × X => p k q.1 q.2) (u,x) := by
  choose d p hd hp hc hi he using automorphism_extension E h hg h2 L hL
  refine ⟨d,p,?_,hp,fun k => (he k).mono fun _ h' => h'.2.1⟩
  refine {
    fix := hd
    cont := fun k => (he k).self_of_nhds.1
    inv := hi
    hol := fun k => (he k).mono fun _ h' => h'.2.2.2
    center := ?_
    cont_base := fun k => (he k).mono fun _ h' => h'.1
    cont_fwd := hc
    fwd := fun k => (he k).mono fun _ h' => h'.2.2.1
    one := hp 1
    mul := fun k l => by rw [hp,hp,hp]; rfl
    inj := ?_ }
  · intro f hf hi'
    have hm : HolomorphicMap f :=
      MarkedMaps.hol_trans (MarkedMaps.hol_trans E.central_forward
        (show HolomorphicMap (liftMap E E E.origin E.origin f) from hf)) E.central_inverse
    have hn : HolomorphicMap f.symm :=
      MarkedMaps.hol_trans (MarkedMaps.hol_trans E.central_forward
        (show HolomorphicMap (liftMap E E E.origin E.origin f.symm) from hi')) E.central_inverse
    exact ⟨⟨f,hm,hn⟩,hp _⟩
  · intro k l he'
    exact Subtype.ext ((hp k).symm.trans (he'.trans (hp l)))

set_option maxHeartbeats 2400000
omit [Fintype ι] in
theorem common_neighborhood {J : Type} [Fintype J] {P : LocalDirections D J}
    (E : P.cover.Embeddings) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (hi : (E.presentation (Homeomorph.refl X)).InjectiveKS)
    (d : ↥(automorphisms X) → E.base → E.base)
    (p : ↥(automorphisms X) → E.base → X ≃ₜ X)
    (he : CentralGroup (E.curveFamily (Homeomorph.refl X)) E.origin d p)
    (hc : ∀ k, ∀ᶠ u in 𝓝 E.origin, ∀ x, ContinuousAt
        (fun q : E.base × X => p k q.1 q.2) (u,x)) :
      ∃ U ∈ 𝓝 E.origin, IsOpen U ∧
        (∀ b ∈ U, Laws d p b) ∧
        (∀ k b, b ∈ U → d k b ∈ U ∧ ContinuousAt (d k) b ∧
          (∀ x, ContinuousAt (fun q : E.base × X => p k q.1 q.2) (b,x)) ∧
          HolomorphicMap (liftMap E E b (d k b) (p k b)) ∧
          HolomorphicMap (liftMap E E b (d k b) (p k b)).symm) ∧
        ∀ b ∈ U, ∀ c ∈ U, ∀ f : Fiber E.projection b ≃ₜ Fiber E.projection c,
          HolomorphicMap f → HolomorphicMap f.symm →
          ∃ k, d k b = c ∧ ∀ x, (f (E.includeFiber b x)).val.2 = p k b x := by
  let _ : ChartedSpace SurfaceMarking.Plane ℂ :=
    Complex.equivRealProdCLM.toHomeomorph.symm.chartedSpace
  let _ : ChartedSpace SurfaceMarking.Plane X := ChartedSpace.comp SurfaceMarking.Plane ℂ X
  let _ := finite_index d p hg h2 he
  let m := Homeomorph.refl X
  obtain ⟨W,hw,_,hl,hd,hor⟩ :=
    shrink_action (E.presentation m) d p hg h2 hi he (E.moving_charts m)
  let V := {b | b ∈ W ∧ ∀ k x, ContinuousAt (fun q : E.base × X => p k q.1 q.2) (b,x)}
  have hv : V ∈ 𝓝 E.origin := inter_mem hw (eventually_all.mpr hc)
  let U := {b | b ∈ interior V ∧ ∀ k, d k b ∈ interior V}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    have hbw := (show b ∈ V from interior_subset hb.1).1
    exact inter_mem (isOpen_interior.mem_nhds hb.1)
      (show ∀ᶠ u in 𝓝 b, ∀ k, d k u ∈ interior V from
        eventually_all.mpr fun k => (hd k b hbw).2.1 (isOpen_interior.mem_nhds (hb.2 k)))
  have hu : E.origin ∈ U := by
    have h₀ := mem_interior_iff_mem_nhds.mpr hv
    exact ⟨h₀,fun k => by rw [he.fix]; exact h₀⟩
  have sub : U ⊆ V := fun _ hb => interior_subset hb.1
  refine ⟨U,ho.mem_nhds hu,ho,fun b hb => hl b (sub hb).1,
    ?_,fun b hb c hc' => hor b (sub hb).1 c (sub hc').1⟩
  intro k b hb
  have hb' := sub hb
  refine ⟨⟨hb.2 k,?_⟩,(hd k b hb'.1).2.1,hb'.2 k,(hd k b hb'.1).2.2⟩
  intro l
  rw [← ((hl b hb'.1).2.2 l k).1]
  exact hb.2 (l*k)


def LocalAction {J : Type} [Fintype J] {P : LocalDirections D J} (E : P.cover.Embeddings) : Prop :=
    ∃ (d : ↥(automorphisms X) → E.base → E.base)
      (p : ↥(automorphisms X) → E.base → X ≃ₜ X),
      (∀ k, d k E.origin = E.origin ∧ p k E.origin = k.val) ∧
      ∃ U ∈ 𝓝 E.origin, IsOpen U ∧
        (∀ b ∈ U, Laws d p b) ∧
        (∀ k b, b ∈ U → d k b ∈ U ∧ ContinuousAt (d k) b ∧
          (∀ x, ContinuousAt (fun q : E.base × X => p k q.1 q.2) (b,x)) ∧
          HolomorphicMap (liftMap E E b (d k b) (p k b)) ∧
          HolomorphicMap (liftMap E E b (d k b) (p k b)).symm) ∧
        ∀ b ∈ U, ∀ c ∈ U, ∀ f : Fiber E.projection b ≃ₜ Fiber E.projection c,
          HolomorphicMap f → HolomorphicMap f.symm →
          ∃ k, d k b = c ∧ ∀ x, (f (E.includeFiber b x)).val.2 = p k b x

set_option maxHeartbeats 2700000
theorem local_action
    (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (L : ((ι → DiskAlgebra) × (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ))
        ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
      ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k))) :
    LocalAction E := by
  have hg' := central_group E h hg h2 L hL
  let d := hg'.choose
  let p := hg'.choose_spec.choose
  have he := hg'.choose_spec.choose_spec.1
  have hp := hg'.choose_spec.choose_spec.2.1
  have hc := hg'.choose_spec.choose_spec.2.2
  have hi := Cover.Embeddings.injectiveKS P E (Homeomorph.refl X) L hL
  exact ⟨d,p,fun k => ⟨he.fix k,hp k⟩, common_neighborhood E hg h2 hi d p he hc⟩


set_option maxHeartbeats 2700000
omit [Fintype ι] in
/-- Construct local deformations on which every isomorphism between
nearby fibers is given by a central automorphism. -/
theorem deformation_with_orbits
    (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g) :
    ∃ n, ∃ D : CurveDisks X (Fin n),
    ∃ (P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1)))
      (E : P.cover.Embeddings),
      (E.presentation (Homeomorph.refl X)).InjectiveKS ∧
      HolomorphicMap (E.includeFiber E.origin) ∧
      HolomorphicMap (E.includeFiber E.origin).symm ∧
      LocalAction E := by
  obtain ⟨n,D,_⟩ := tangent_disk_system h
  obtain ⟨P,E,hf,hr,_,hi,L,hL⟩ :=
    Cover.Embeddings.family_with_injectiveKS D h hg h2 (Homeomorph.refl X)
  exact ⟨n,D,P,E,hi,hf,hr,local_action E h hg h2 L hL⟩


end ProductComparison
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end