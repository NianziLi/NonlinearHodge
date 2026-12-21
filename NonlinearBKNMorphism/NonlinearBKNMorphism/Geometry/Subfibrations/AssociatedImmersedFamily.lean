import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedConnection
import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedStableFiber
import NonlinearBKNMorphism.Geometry.Correspondence.SubfibrationGeometry

/-!
# Associated sub-fibrations as actual immersed families

The criterion for the Higgs tensor and the criterion for the horizontal lift
are stated using the same immersed family on the associated orbit spaces.
The real data are obtained from the actual complex structure, complex field
and the descended principal connection.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G : ComplexManifold.{u}} {P E : Type u}
    [Group G.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    {D : Principal S G P E} {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]


open Graphs
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

local instance familyReal (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    IsManifold 𝓘(ℝ,T.model) ∞ T.carrier := realAtlasOfComplex _ _

local instance familyFinite (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    FiniteDimensional ℝ T.model :=
  Module.Finite.trans ℂ T.model

variable [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [Nonempty Y.carrier]

namespace Atlas

variable (C : Atlas D Y) [C.Holomorphic]

local notation "B" => 𝓘(ℝ,S.model)
local notation "N" => 𝓘(ℝ,S.model × Y.model)

def complexStructure : TotalJ C.bundle where
  J x := Complex.I • LinearMap.id (R := ℝ) (M := S.model × Y.model)
  square x v := by
    change Complex.I • Complex.I • (show S.model × Y.model from v) = -v
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
    rfl
  vertical _ _ := rfl
  base x a := by
    let h := C.holomorphic_proj x
    have hd := (C.smooth_proj x).mdifferentiableAt (by simp)
    exact (real_mfderiv_complex h hd (Complex.I • (show S.model × Y.model from a))).trans
      (((show (S.model × Y.model) →L[ℂ] S.model from
          mfderiv 𝓘(ℂ,S.model × Y.model) 𝓘(ℂ,S.model) C.proj x).map_smul Complex.I a).trans
        (congrArg (fun v : S.model => Complex.I • v) (real_mfderiv_complex h hd a).symm))

def splitting (Ω : PrincipalConnection D) : Horizontal C.bundle :=
  ⟨(C.connection Ω).lift,(C.connection Ω).right⟩

def tensor (Φ : C.PrincipalField) : HiggsTensor C.bundle where
  theta x :=
    let l : S.model →L[ℂ] S.model × Y.model := (C.associatedObject Φ).theta x
    (l.restrictScalars ℝ).toLinearMap.codRestrict
      (verticalSpace S.model Y.model C.proj x) (fun v => by
        exact (real_mfderiv_complex (C.holomorphic_proj x)
          ((C.smooth_proj x).mdifferentiableAt (by simp)) (l v)).trans
          ((C.associatedObject Φ).vertical x v))
  linear_I x b := by
    apply Subtype.ext
    exact (show S.model →L[ℂ] S.model × Y.model from
      (C.associatedObject Φ).theta x).map_smul Complex.I b

end Atlas


variable {H : ComplexManifold.{u}} {Q F : Type u} [Group H.carrier]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} {R : Reduction A D}
    {Z : ComplexManifold.{u}} [MulAction H.carrier Z.carrier]
    [NormedSpace ℝ Z.model] [IsScalarTower ℝ ℂ Z.model] [Nonempty Z.carrier]

namespace Reduction.FiberMap

variable (i : R.FiberMap Z Y) (C : Atlas A Z) (ha : HolomorphicAction G Y)
    [C.Holomorphic]

local notation "B" => 𝓘(ℝ,S.model)
local notation "M" => 𝓘(ℝ,S.model × Z.model)
local notation "N" => 𝓘(ℝ,S.model × Y.model)
local notation "U" => 𝓘(ℂ,S.model)
local notation "V" => 𝓘(ℂ,S.model × Z.model)
local notation "W" => 𝓘(ℂ,S.model × Y.model)

variable (hi : ∀ z, Function.Injective (mfderiv 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model) i.incl z))

omit [Nonempty Y.carrier] [Nonempty Z.carrier] in
theorem differential_real (x : C.Space) (v : S.model × Z.model) :
    mfderiv M N (i.induced C ha) x v = mfderiv V W (i.induced C ha) x v :=
  real_mfderiv_complex (i.differentiable C ha ℂ i.hol x)
    ((i.smooth_induced C ha x).mdifferentiableAt (by simp)) v

omit [Nonempty Y.carrier] [Nonempty Z.carrier] in
theorem differential_I (x : C.Space) (v : S.model × Z.model) :
    mfderiv M N (i.induced C ha) x (Complex.I • v) =
      Complex.I • (show S.model × Y.model from mfderiv M N (i.induced C ha) x v) :=
  (i.differential_real C ha x (Complex.I • v)).trans
    (((show (S.model × Z.model) →L[ℂ] (S.model × Y.model) from
       mfderiv V W (i.induced C ha) x).map_smul Complex.I v).trans
       (congrArg (fun w : S.model × Y.model => Complex.I • w)
          (i.differential_real C ha x v).symm))


def family : ImmersedFamily (R.ambient C ha).complexStructure
    (S.model × Z.model) C.Space where
  u := i.induced C ha
  smooth := i.smooth_induced C ha
  surj := by
    change Function.Surjective ((R.ambient C ha).proj ∘ i.induced C ha)
    rw [show (R.ambient C ha).proj ∘ i.induced C ha = C.proj from funext (i.over C ha)]
    exact projection_surjective A Z
  π x := (mfderiv V U C.proj x).toLinearMap
  projection x v := by
    change mfderiv V U C.proj x v =
      mfderiv M B ((R.ambient C ha).proj ∘ i.induced C ha) x v
    rw [show (R.ambient C ha).proj ∘ i.induced C ha = C.proj from funext (i.over C ha)]
    exact (real_mfderiv_complex (C.holomorphic_proj x)
      ((C.smooth_proj x).mdifferentiableAt (by simp)) v).symm
  onto := C.submersion ℂ
  hol x v _ := i.differential_I C ha x v
  immersion x v _ hv := by
    apply i.immersion C ha ℂ i.hol hi x
    exact (i.differential_real C ha x v).symm.trans
      (hv.trans (map_zero (mfderiv V W (i.induced C ha) x)).symm)

theorem family_projection (x : C.Space) (v : S.model × Z.model) :
    (i.family C ha hi).π x v = mfderiv M B C.proj x v :=
  (real_mfderiv_complex (C.holomorphic_proj x)
    ((C.smooth_proj x).mdifferentiableAt (by simp)) v).symm

theorem family_flat (Ω : PrincipalConnection D) (hΩ : R.Preserves Ω) :
    (i.family C ha hi).IsFlat ((R.ambient C ha).splitting Ω) := by
  intro x v
  let fam := i.family C ha hi
  obtain ⟨u,h₁,h₂⟩ := i.horizontal_tangent C ha Ω hΩ x (fam.π x v)
  refine ⟨v - (show S.model × Z.model from u),?_,?_⟩
  · rw [map_sub]
    exact sub_eq_zero.mpr ((i.family_projection C ha hi x u).trans h₁).symm
  · rw [map_sub]
    exact congrArg (fun z => fam.du x v - z)
      (h₂.trans ((R.ambient C ha).connection_lift Ω _ _).symm)


theorem family_higgs (Φ : (R.ambient C ha).PrincipalField)
    (hΦ : ∀ (s : S.carrier) (v : S.model),
      ∃ b : H.model, mfderiv 𝓘(ℂ,H.model) 𝓘(ℂ,G.model) R.group 1 b = Φ.parameter s s v) :
    (i.family C ha hi).IsHiggs ((R.ambient C ha).tensor Φ) := by
  intro x v
  constructor
  · refine ⟨0,map_zero _,?_⟩
    rw [map_zero]
    let d : (S.model × Z.model) → S.model × Y.model :=
      mfderiv M N (i.induced C ha) x
    have hc : d (Complex.I • v) = Complex.I • d v := i.differential_I C ha x v
    change (0 : S.model × Y.model) =
      (2 : ℝ)⁻¹ • (d v + Complex.I • d (Complex.I • v))
    rw [hc,smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]
  · obtain ⟨u,h₁,h₂⟩ := i.higgs_tangent C ha Φ hΦ x ((i.family C ha hi).π x v)
    exact ⟨u,h₁,(i.differential_real C ha x u).trans h₂⟩

end Reduction.FiberMap
end NonlinearBKNMorphism.Subfibrations.Associated
