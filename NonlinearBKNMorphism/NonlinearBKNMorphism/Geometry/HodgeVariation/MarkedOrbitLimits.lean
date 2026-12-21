import NonlinearBKNMorphism.Geometry.HodgeVariation.MovingHolomorphicComparisons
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

theorem fiber_faithful (o : SurfaceOrientation S) (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hy : ∀ b, ComplexAtlas (Fiber q b))
    (hn : Continuous (fun z : B × S => (n z.1 z.2).val))
    (ρ : Y → S) (hρ : Continuous ρ) (hi : ∀ b s, ρ (n b s).val = s)
    (orb : OrbitData q G b₀) (a : G) (b : B)
    (ha : ∀ y : Fiber q b, y.val = a • y.val) : a = 1 := by
  have ht := centerHomotopy n hn ρ hρ hi orb a b b (Homeomorph.refl _) ha
    (MarkedMaps.Respects.refl o _)
  let _ := (n b₀).t2Space
  let _ := (n b₀).compactSpace
  have eq := markedRigidityOfSurfaceGenus (hy b₀) hg h2 (n b₀) (n b₀)
    (central orb.over orb.fix a) (Homeomorph.refl _) (orb.hol a) (MarkedMaps.hol_refl _)
    ht (ContinuousMap.Homotopic.refl _)
  apply orb.faithful
  intro y
  change (central orb.over orb.fix a y).val = y.val
  rw [eq]
  rfl

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace V A] [ChartedSpace W B]
  {x : A} {y : B} {f : Fiber p x ≃ₜ Fiber q y}

omit [CompactSpace S] [T2Space S] [PathConnectedSpace B] in
theorem motion_continuous (E : Extension V W o m n f)
    (hn : Continuous (fun z : B × S => (n z.1 z.2).val)) (s : S) :
    Continuous (fun z : E.U => (E.iso z (m z.val s)).val) := by
  have hb : Continuous (fun z : E.U => E.base z.val) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (E.analytic _ z.property).continuousAt.comp continuous_subtype_val.continuousAt
  have hs : Continuous (fun z : E.U => (E.motion z).e s) :=
    E.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  simp only [E.change]
  exact hn.comp (hb.prodMk hs)

omit [CompactSpace S] [T2Space S] [PathConnectedSpace B] in
theorem motion_is_marked (E : Extension V W o m n f)
    (ρ : Y → S) (hi : ∀ b s, ρ (n b s).val = s)
    (z : E.U) {b : B} (k : Fiber p z.val ≃ₜ Fiber q b)
    (h : MarkedMaps.Respects o (m z.val) (n b) k)
    (he : ∀ s, (k (m z.val s)).val = (E.iso z (m z.val s)).val) :
    isotopyClass o (E.motion z) = isotopyClass o (MarkedMaps.unitMark o) := by
  obtain ⟨a,ha,he'⟩ := h
  have heq : (E.motion z).e = a.e := by
    ext s
    have hρ := congrArg ρ (he s)
    rw [E.change,he',hi,hi] at hρ
    exact hρ.symm
  suffices E.motion z = a by rw [this,ha]
  generalize E.motion z = c at *
  cases c
  cases a
  cases heq
  rfl

omit [CompactSpace S] [T2Space S] [PathConnectedSpace B] in
theorem recovers_mark (E : Extension V W o m n f)
    (h : isotopyClass o (E.motion ⟨x,E.mem⟩) = isotopyClass o (MarkedMaps.unitMark o)) :
    MarkedMaps.Respects o (m x) (n y) f := by
  refine ⟨E.motion ⟨x,E.mem⟩,h,fun s => Subtype.ext ?_⟩
  have he := congrArg Subtype.val (E.change ⟨x,E.mem⟩ s)
  change (E.iso ⟨x,E.mem⟩ (m x s)).val = (n (E.base x) ((E.motion ⟨x,E.mem⟩).e s)).val at he
  rw [E.atCenter,E.center] at he
  exact he

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
