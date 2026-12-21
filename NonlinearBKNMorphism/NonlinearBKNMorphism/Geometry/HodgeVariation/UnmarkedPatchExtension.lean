import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedPatchInjection
import NonlinearBKNMorphism.Geometry.HodgeVariation.SmoothChartPaths
import Mathlib.Topology.Algebra.MulAction

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPatch
open MarkedGluing MarkedPoints

universe u v
variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}

section Motions
variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [ChartedSpace V A] [IsManifold 𝓘(ℝ,V) ∞ A]

omit [IsManifold 𝓘(ℝ,V) ∞ A] in
private theorem along (H : A → S → S)
    (h : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,Plane) ∞ (fun z : A × S => H z.1 z.2))
    (γ : ℝ → A) (hγ : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,V) ∞ γ (Icc (0 : ℝ) 1)) :
    SmoothOnCylinder (fun t => H (γ t)) := by
  let D := {z : ℝ × S | z.1 ∈ Icc (0 : ℝ) 1}
  have h₁ : ContMDiffOn ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,ℝ) ∞
      (fun z : ℝ × S => z.1) D := contMDiff_fst.contMDiffOn
  have h₂ : ContMDiffOn ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,Plane) ∞
      (fun z : ℝ × S => z.2) D := contMDiff_snd.contMDiffOn
  exact h.comp_contMDiffOn ((hγ.comp h₁ (fun _ hz => hz)).prodMk h₂)

theorem locallyConstant (a : A → DirectDiffeo o)
    (hs : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,Plane) ∞
      (fun z : A × S => (a z.1).e z.2))
    (hi : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,Plane) ∞
      (fun z : A × S => (a z.1).e.symm z.2)) (x : A) :
    ∀ᶠ z in 𝓝 x, isotopyClass o (a x) = isotopyClass o (a z) := by
  filter_upwards [smoothPathToNearby V x] with z hz
  obtain ⟨γ,hγ,h₀,h₁⟩ := hz
  exact Quot.sound (show SmoothlyIsotopic o (a x) (a z) from
    ⟨a ∘ γ,congrArg a h₀,congrArg a h₁,along (fun b s => (a b).e s) hs γ hγ,
      along (fun b s => (a b).e.symm s) hi γ hγ⟩)

private theorem direct_ext {a b : DirectDiffeo o} (he : ∀ s, a.e s = b.e s) : a = b := by
  have e := Equiv.ext he
  cases a
  cases b
  cases e
  rfl

end Motions

section Extension
variable {A B : Type*} {X Y : Type u}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  {p : X → A} {q : Y → B}
  [∀ a, ChartedSpace ℂ (Fiber p a)] [∀ b, ChartedSpace ℂ (Fiber q b)]
  {m : ∀ a, S ≃ₜ Fiber p a} {n : ∀ b, S ≃ₜ Fiber q b}

/-- An unmarked extension of one fiber isomorphism. Its holomorphic
base map and fiber isomorphisms are specified before any claim about
an isotopy class. In the two smooth products we require a jointly
smooth change and inverse, allowing any mapping class. -/
structure Extension (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace V A] [ChartedSpace W B]
    (o : SurfaceOrientation S) (m : ∀ a, S ≃ₜ Fiber p a) (n : ∀ b, S ≃ₜ Fiber q b)
    {x : A} {y : B} (f : Fiber p x ≃ₜ Fiber q y) where
  U : Opens A
  mem : x ∈ U
  base : A → B
  center : base x = y
  analytic : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,W) 1 base z
  iso : ∀ z : U, Fiber p z.val ≃ₜ Fiber q (base z.val)
  hol : ∀ z : U, HolomorphicMap (iso z)
  inv : ∀ z : U, HolomorphicMap (iso z).symm
  atCenter : ∀ w, (iso ⟨x,mem⟩ w).val = (f w).val
  motion : U → DirectDiffeo o
  change : ∀ z : U, ∀ s, iso z (m z.val s) = n (base z.val) ((motion z).e s)
  smooth : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,Plane) ∞
    (fun z : U × S => (motion z.1).e z.2)
  inverseSmooth : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,Plane) ∞
    (fun z : U × S => (motion z.1).e.symm z.2)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace V A] [ChartedSpace W B]
  [IsManifold 𝓘(ℝ,V) ∞ A] {x : A} {y : B} {f : Fiber p x ≃ₜ Fiber q y}

omit [IsManifold 𝓘(ℝ,V) ∞ A] in
theorem Extension.markAtCenter (E : Extension V W o m n f)
    (hf : MarkedMaps.Respects o (m x) (n y) f) :
    isotopyClass o (E.motion ⟨x,E.mem⟩) = isotopyClass o (MarkedMaps.unitMark o) := by
  obtain ⟨r,hr,he⟩ := hf
  suffices H : E.motion ⟨x,E.mem⟩ = r by rw [H,hr]
  apply direct_ext
  intro s
  have h : (n (E.base x) ((E.motion ⟨x,E.mem⟩).e s)).val = (n y (r.e s)).val := by
    exact (congrArg Subtype.val (E.change ⟨x,E.mem⟩ s)).symm.trans
      ((E.atCenter (m x s)).trans (congrArg Subtype.val (he s)))
  rw [E.center] at h
  exact (n y).injective (Subtype.ext h)

/-- Transporting the central marking uses actual smooth paths. In
particular no marked deformation property is needed as an input. -/
theorem Extension.nearby (E : Extension V W o m n f)
    (hf : MarkedMaps.Respects o (m x) (n y) f) :
    ∀ᶠ z in 𝓝 x, Nonempty (Comparison o m n E.base z) := by
  let x' : E.U := ⟨x,E.mem⟩
  have hmap : Filter.map (Subtype.val : E.U → A) (𝓝 x') = 𝓝 x :=
    E.U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x'
  rw [← hmap,eventually_map]
  filter_upwards [locallyConstant E.motion E.smooth E.inverseSmooth x'] with z hz
  exact ⟨⟨E.iso z,E.hol z,E.inv z,
    ⟨E.motion z,hz.symm.trans (E.markAtCenter hf),E.change z⟩⟩⟩

/-- The two parameter values classify the same marked curve on an
actual neighborhood, without first putting a topology on the quotient. -/
theorem Extension.nearbyClass (E : Extension V W o m n f)
    (hx : ∀ a, ComplexAtlas (Fiber p a)) (hy : ∀ b, ComplexAtlas (Fiber q b))
    (hf : MarkedMaps.Respects o (m x) (n y) f) :
    ∀ᶠ z in 𝓝 x, classifier o hx m z = classifier o hy n (E.base z) := by
  filter_upwards [E.nearby hf] with z hz
  obtain ⟨c⟩ := hz
  exact class_eq.mpr ⟨⟨c.e,c.hol,c.inv,c.mark⟩⟩

end Extension

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPatch
end
