import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedHiggsField

/-!
# The associated Higgs sub-fibration

From a principal reduction and a compatible holomorphic inclusion of
the typical fibers, construct the map of associated quotients. Its
differential carries vertical tangent vectors onto a space containing
the value of the globally glued associated Higgs field. No flow or
coordinate formula for the induced map is an input.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G H : ComplexManifold.{u}} {P E Q F : Type u}
    [Group G.carrier] [Group H.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} {D : Principal S G P E}

variable {Y Z : ComplexManifold.{u}}
    [MulAction G.carrier Y.carrier] [MulAction H.carrier Z.carrier]
    {R : Reduction A D} (i : R.FiberMap Z Y) (C : Atlas A Z)
    (ha : HolomorphicAction G Y)

local notation "B" => 𝓘(ℂ,S.model)
local notation "V" => 𝓘(ℂ,Z.model)
local notation "W" => 𝓘(ℂ,Y.model)
local notation "M" => 𝓘(ℂ,S.model × Z.model)
local notation "N" => 𝓘(ℂ,S.model × Y.model)
local notation "IG" => 𝓘(ℂ,G.model)
local notation "IH" => 𝓘(ℂ,H.model)

namespace Reduction.FiberMap

include C ha in
theorem orbit_related (z : Z.carrier) (a : H.model) :
    mfderiv V W i.incl z (mfderiv IH V (fun h : H.carrier => h • z) 1 a) =
      mfderiv IG W (fun g : G.carrier => g • i.incl z) 1 (mfderiv IH IG R.group 1 a) := by
  let p := fun h : H.carrier => h • z
  let q := fun g : G.carrier => g • i.incl z
  have hp : MDifferentiable IH V p :=
    C.action.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have hq : MDifferentiable IG W q :=
    ha.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have he : i.incl ∘ p = q ∘ R.group := funext fun h => i.equivariant h z
  have d := mfderiv_comp (1 : H.carrier) (i.hol _) (hp 1)
  have e := mfderiv_comp (1 : H.carrier) (hq _) (R.hol 1)
  rw [he] at d
  have h := DFunLike.congr_fun (d.symm.trans e) a
  change (show Y.model from mfderiv V W i.incl (p 1) (mfderiv IH V p 1 a)) =
    mfderiv IG W q (R.group 1) (mfderiv IH IG R.group 1 a) at h
  rw [show p 1 = z from one_smul H.carrier z,map_one] at h
  exact h


variable [C.Holomorphic] [Nonempty Y.carrier]

/-- The vertical image contains every contraction of the associated
Higgs field when the principal coefficient lies in the reduced Lie
algebra. Only the coefficient at the center of each frame is used. -/
theorem higgs_tangent (Φ : (R.ambient C ha).PrincipalField)
    (hΦ : ∀ (s : S.carrier) (v : S.model),
      ∃ b : H.model, mfderiv IH IG R.group 1 b = Φ.parameter s s v)
    (x : C.Space) (v : S.model) :
    ∃ u, mfderiv M B C.proj x u = 0 ∧
      mfderiv M N (i.induced C ha) x u =
        ((R.ambient C ha).associatedObject Φ).theta (i.induced C ha x) v := by
  let s := C.proj x
  let T := R.ambient C ha
  let y := i.induced C ha x
  have hx : C.proj x ∈ (R.adapted (C.frame s)).dom := (R.adapted (C.frame s)).mem
  have hy : y ∈ (T.product s).source := by
    change (R.ambient C ha).proj (i.induced C ha x) ∈ (R.adapted (C.frame s)).dom
    rwa [i.over]
  let w := (T.associatedObject Φ).theta y v
  have h := T.field_velocity Φ s hy v
  have he : T.product s y = (s,i.incl (C.product s x).2) := i.induced_product C ha s hx
  have hp : T.proj y = s := i.over C ha x
  rw [he,hp] at h
  obtain ⟨b,hb⟩ := hΦ s v
  apply i.vertical_tangent C ha ℂ i.hol s hx w
  · exact (T.associatedObject Φ).vertical y v
  · let z := (C.product s x).2
    refine ⟨mfderiv IH V (fun g : H.carrier => g • z) 1 b,?_⟩
    have hr := i.orbit_related C ha z b
    have h₁ := congrArg Prod.snd h
    refine hr.trans ?_
    have h₂ := congrArg (fun a : G.model =>
      (show Y.model from mfderiv IG W (fun g : G.carrier => g • i.incl z) 1 a)) hb
    exact h₂.trans h₁.symm


/-- Proposition 5.17. The associated projection is a surjective
holomorphic submersion with typical fiber Z, and the induced map is
a holomorphic immersion over S satisfying the Higgs tangent test. -/
theorem associatedHiggsSubfibration [Nonempty Z.carrier]
    (hdi : ∀ z, Function.Injective (mfderiv V W i.incl z))
    (Φ : (R.ambient C ha).PrincipalField)
    (hΦ : ∀ (s : S.carrier) (v : S.model),
      ∃ b : H.model, mfderiv IH IG R.group 1 b = Φ.parameter s s v) :
    Function.Surjective C.proj ∧ MDifferentiable M B C.proj ∧
    (∀ x, Function.Surjective (mfderiv M B C.proj x)) ∧
    (R.ambient C ha).proj ∘ i.induced C ha = C.proj ∧
    MDifferentiable M N (i.induced C ha) ∧
    (∀ x, Function.Injective (mfderiv M N (i.induced C ha) x)) ∧
    (∀ (x : C.Space) (v : S.model), ∃ u, mfderiv M B C.proj x u = 0 ∧
      mfderiv M N (i.induced C ha) x u =
        ((R.ambient C ha).associatedObject Φ).theta (i.induced C ha x) v) :=
  ⟨projection_surjective A Z,C.holomorphic_proj,C.submersion ℂ,funext (i.over C ha),
    i.differentiable C ha ℂ i.hol,i.immersion C ha ℂ i.hol hdi,i.higgs_tangent C ha Φ hΦ⟩

end Reduction.FiberMap
end NonlinearBKNMorphism.Subfibrations.Associated
