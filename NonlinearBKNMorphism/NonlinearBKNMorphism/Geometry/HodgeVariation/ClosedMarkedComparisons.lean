import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedOrbitLimits
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  [CompactSpace S] [T2Space S] {g : ℕ}
  {A B : Type*} {X Y : Type u} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
  {p : X → A} {q : Y → B}
  [∀ a, ChartedSpace ℂ (Fiber p a)] [∀ b, ChartedSpace ℂ (Fiber q b)]
  {m : ∀ a, S ≃ₜ Fiber p a} {n : ∀ b, S ≃ₜ Fiber q b}
  {G : Type*} [Group G] [MulAction G B] [MulAction G Y] [ContinuousConstSMul G Y]
  [PathConnectedSpace B] {b₀ : B}


variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace V A] [ChartedSpace W B]
  [IsManifold 𝓘(ℝ,V) ∞ A] [Finite G] [T2Space Y]
  {R : Type*} [TopologicalSpace R] {x : R → A} {y : R → B}
  {f : ∀ r, Fiber p (x r) ≃ₜ Fiber q (y r)}

def good (o : SurfaceOrientation S) (m : ∀ a, S ≃ₜ Fiber p a)
    (n : ∀ b, S ≃ₜ Fiber q b) (f : ∀ r, Fiber p (x r) ≃ₜ Fiber q (y r)) : Set R :=
  {r | HolomorphicMap (f r) ∧ HolomorphicMap (f r).symm ∧
    MarkedMaps.Respects o (m (x r)) (n (y r)) (f r)}

omit [TopologicalSpace R] [CompactSpace S] [T2Space S] [PathConnectedSpace B] [Finite G] [T2Space Y]
    [IsManifold 𝓘(ℝ,V) ∞ A] in
theorem compare_extension (orb : OrbitData q G b₀)
    {r : R} (E : Extension V W o m n (f r))
    (t : R) (ht : t ∈ good o m n f) (h : x t ∈ E.U) :
    ∃ a : G, ∀ s, (f t (m (x t) s)).val = a • (E.iso ⟨x t,h⟩ (m (x t) s)).val := by
  let z : E.U := ⟨x t,h⟩
  obtain ⟨a,_,ha⟩ := orb.orbit (E.base (x t)) (y t) ((E.iso z).symm.trans (f t))
    (MarkedMaps.hol_trans (E.inv z) ht.1) (MarkedMaps.hol_trans ht.2.1 (E.hol z))
  refine ⟨a,fun s => ?_⟩
  simpa only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using
    ha (E.iso z (m (x t) s))

/-- The smooth isotopy condition is closed *on the locus of
biholomorphisms*. A local extension accounts for one comparison. Each
nearby comparison differs from it by a group element. At the limit this
element fixes a whole fiber, so faithfulness forces it to be trivial. -/
theorem marked_closed (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hy : ∀ b, ComplexAtlas (Fiber q b))
    (hn : Continuous (fun z : B × S => (n z.1 z.2).val))
    (ρ : Y → S) (hρ : Continuous ρ) (hi : ∀ b s, ρ (n b s).val = s)
    (orb : OrbitData q G b₀) (ext : Extends V W o m n)
    (hx : Continuous x) (hc : ∀ s, Continuous (fun t => (f t (m (x t) s)).val))
    (hhol : IsClosed {r | HolomorphicMap (f r)})
    (hinv : IsClosed {r | HolomorphicMap (f r).symm}) :
    IsClosed (good o m n f) := by
  apply isClosed_iff_frequently.mpr
  intro r hr
  have h₁ := isClosed_iff_frequently.mp hhol r (hr.mono fun _ h => h.1)
  have h₂ := isClosed_iff_frequently.mp hinv r (hr.mono fun _ h => h.2.1)
  obtain ⟨E⟩ := ext (x r) (y r) (f r) h₁ h₂
  let U : Opens R := ⟨x ⁻¹' (E.U : Set A),E.U.isOpen.preimage hx⟩
  let j : U → E.U := fun t => ⟨x t.val,t.property⟩
  have hj : Continuous j := (hx.comp continuous_subtype_val).subtype_mk _
  let z : U := ⟨r,E.mem⟩
  have hr' : ∃ᶠ t : U in 𝓝 z, t.val ∈ good o m n f := by
    rw [← frequently_map]
    exact (U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq z).symm ▸ hr
  have ha : ∃ᶠ t : U in 𝓝 z, ∃ a : G,
      t.val ∈ good o m n f ∧
      ∀ s, (f t.val (m (x t.val) s)).val = a • (E.iso (j t) (m (x t.val) s)).val := by
    apply hr'.mono
    intro t ht
    obtain ⟨a,h⟩ := compare_extension orb E t.val ht t.property
    exact ⟨a,ht,h⟩
  obtain ⟨a,ha⟩ := frequently_exists.mp ha
  have he (s : S) : (f r (m (x r) s)).val = a • (f r (m (x r) s)).val := by
    have hcl := isClosed_eq ((hc s).comp (continuous_subtype_val (p := (· ∈ U))))
      ((continuous_const_smul a).comp ((motion_continuous E hn s).comp hj))
    have h := isClosed_iff_frequently.mp hcl z (ha.mono fun _ h => h.2 s)
    exact h.trans (congrArg (a • ·) (E.atCenter (m (x r) s)))
  have h1 : a = 1 := by
    apply fiber_faithful o hg h2 hy hn ρ hρ hi orb a (y r)
    intro w
    obtain ⟨s,hs⟩ := ((m (x r)).trans (f r)).surjective w
    rw [← hs]
    exact he s
  subst a
  have hs := hj.continuousAt.tendsto.eventually
    (MarkedPatch.locallyConstant E.motion E.smooth E.inverseSmooth (j z))
  obtain ⟨t,⟨ht,ht'⟩,he'⟩ := (ha.and_eventually hs).exists
  refine ⟨h₁,h₂,recovers_mark E (he'.trans ?_)⟩
  exact motion_is_marked E ρ hi (j t) (f t.val) ht.2.2 (fun s => by
    simpa only [one_smul] using ht' s)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
