import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedHorizontal
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

/-!
# Restricting an action to an invariant complex submanifold

A closed holomorphic embedding of the fiber and setwise preservation
by the subgroup suffice. The induced action and the equivariance used
in the associated quotient are constructed here. Holomorphicity of the
action follows by a real local left inverse and complex linearity of the
injective tangent map.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

section Lift

variable {X Y Z U V W : Type*}
    [TopologicalSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    [IsScalarTower ℝ ℂ U] [FiniteDimensional ℂ U] [ChartedSpace U X] [IsManifold 𝓘(ℂ,U) ∞ X]
    [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V Z] [IsManifold 𝓘(ℂ,V) ∞ Z]
    [TopologicalSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [ChartedSpace W Y] [IsManifold 𝓘(ℂ,W) ∞ Y]

local notation "CU" => 𝓘(ℂ,U)
local notation "CV" => 𝓘(ℂ,V)
local notation "CW" => 𝓘(ℂ,W)
local notation "RU" => 𝓘(ℝ,U)
local notation "RV" => 𝓘(ℝ,V)
local notation "RW" => 𝓘(ℝ,W)

theorem holomorphic_into {f : X → Z} {i : Z → Y}
    (hi : MDifferentiable CV CW i) (hd : ∀ z, Function.Injective (mfderiv CV CW i z))
    (he : Topology.IsEmbedding i) (hf : MDifferentiable CU CW (i ∘ f)) :
    MDifferentiable CU CV f := by
  let _ := realAtlasOfComplex V Z
  let _ := realAtlasOfComplex W Y
  let _ := FiniteDimensional.trans ℝ ℂ V
  let _ := FiniteDimensional.trans ℝ ℂ W
  have hi' := smooth_of_complex (holomorphic_smooth hi)
  have hr := hi'.mdifferentiable (by simp)
  have hr' := (smooth_of_complex (holomorphic_smooth hf)).mdifferentiable (by simp)
  intro x
  have hinj : Function.Injective (mfderiv RV RW i (f x)) := by
    intro a b h
    exact hd (f x) ((real_mfderiv_complex (hi _) (hr _) a).symm.trans
      (h.trans (real_mfderiv_complex (hi _) (hr _) b)))
  obtain ⟨r,h₁,h₂⟩ := Graphs.Immersed.leftInverse (hi' (f x)) hinj
  have hc : ContinuousAt f x := he.isInducing.continuousAt_iff.mpr (hf x).continuousAt
  have hx : MDifferentiableAt RU RV f x :=
    ((h₁.mdifferentiableAt (by simp)).comp x (hr' x)).congr_of_eventuallyEq
      (h₂.comp_tendsto hc).symm
  let u : U →L[ℝ] V := mfderiv RU RV f x
  let A : V →L[ℂ] W := mfderiv CV CW i (f x)
  let B : U →L[ℂ] W := mfderiv CU CW (i ∘ f) x
  have image (v : U) : A (u v) = B v :=
    (real_mfderiv_complex (hi _) (hr _) (u v)).symm.trans
      ((DFunLike.congr_fun (mfderiv_comp x (hr (f x)) hx).symm v).trans
        (real_mfderiv_complex (hf x) (hr' x) v))
  have linear (v : U) : u (Complex.I • v) = Complex.I • u v := by
    apply hd (f x)
    change A (u (Complex.I • v)) = A (Complex.I • u v)
    rw [image,map_smul,map_smul,image]
  have h : DifferentiableWithinAt ℝ (writtenInExtChartAt CU CV x f)
      (range (id : U → U)) (extChartAt CU x x) :=
    hx.differentiableWithinAt_writtenInExtChartAt
  rw [range_id,differentiableWithinAt_univ] at h
  apply mdifferentiableAt_of_complex_realChartDerivative hc h
  have eq : u = fderiv ℝ (writtenInExtChartAt CU CV x f) (extChartAt CU x x) := by
    unfold u mfderiv
    rw [ite_eq_left hx]
    change fderivWithin ℝ (writtenInExtChartAt CU CV x f) (range (id : U → U))
      (extChartAt CU x x) = _
    rw [range_id,fderivWithin_univ]
  rw [← eq]
  exact linear

end Lift


universe u

variable {S G H : ComplexManifold.{u}} {P E Q F : Type u}
    [Group G.carrier] [Group H.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} {D : Principal S G P E}

namespace Reduction

structure StableFiber (R : Reduction A D) (Z Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier] where
  incl : Z.carrier → Y.carrier
  hol : MDifferentiable 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model) incl
  closed : Topology.IsClosedEmbedding incl
  immersion : ∀ z, Function.Injective (mfderiv 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model) incl z)
  stable : ∀ h z, R.group h • incl z ∈ range incl

namespace StableFiber

variable {R : Reduction A D} {Y Z : ComplexManifold.{u}}
    [MulAction G.carrier Y.carrier] (i : R.StableFiber Z Y)

def lift (h : H.carrier) (z : Z.carrier) : Z.carrier := (i.stable h z).choose

theorem lift_eq (h : H.carrier) (z : Z.carrier) :
    i.incl (i.lift h z) = R.group h • i.incl z := (i.stable h z).choose_spec

@[instance_reducible] def action : MulAction H.carrier Z.carrier where
  smul := i.lift
  one_smul z := by
    apply i.closed.injective
    change i.incl (i.lift 1 z) = _
    rw [i.lift_eq,map_one,one_smul]
  mul_smul g h z := by
    apply i.closed.injective
    change i.incl (i.lift (g*h) z) = i.incl (i.lift g (i.lift h z))
    rw [i.lift_eq,i.lift_eq,i.lift_eq,map_mul,mul_smul]

def fiberMap : let _ := i.action; R.FiberMap Z Y :=
  let _ := i.action
  ⟨i.incl,i.lift_eq,i.hol⟩

variable [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [NormedSpace ℝ Z.model] [IsScalarTower ℝ ℂ Z.model]

theorem holomorphic (ha : HolomorphicAction G Y) :
    let _ := i.action
    HolomorphicAction H Z := by
  let _ := i.action
  let _ : ChartedSpace (H.model × Z.model) (H.carrier × Z.carrier) :=
    prodChartedSpace H.model H.carrier Z.model Z.carrier
  let _ : IsManifold 𝓘(ℂ,H.model × Z.model) ∞ (H.carrier × Z.carrier) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod H.carrier Z.carrier
  change MDifferentiable (ModelWithCorners.prod 𝓘(ℂ,H.model) 𝓘(ℂ,Z.model))
    𝓘(ℂ,Z.model) (fun p : H.carrier × Z.carrier => i.lift p.1 p.2)
  rw [← modelWithCornersSelf_prod]
  apply holomorphic_into i.hol i.immersion i.closed.isEmbedding
  rw [modelWithCornersSelf_prod]
  have he : i.incl ∘ (fun p : H.carrier × Z.carrier => i.lift p.1 p.2) =
      (fun z : G.carrier × Y.carrier => z.1 • z.2) ∘ Prod.map R.group i.incl :=
    funext fun p => i.lift_eq p.1 p.2
  rw [he]
  exact ha.comp (R.hol.prodMap i.hol)


/-- The source atlas on the quotient by the subgroup, with its
action supplied by invariance of the closed embedded fiber. -/
def source (ha : HolomorphicAction G Y) (c : ∀ s, Frame A s) :
    let _ := i.action
    Atlas A Z :=
  let _ := i.action
  ⟨c,i.holomorphic ha⟩

variable [Nonempty Y.carrier] [Nonempty Z.carrier]

/-- The geometric conclusions of Proposition 5.17 for a stable
submanifold. The hypotheses about transition functions and Higgs
coefficients use the chosen reduction frames, indexed by base points. -/
theorem higgs (ha : HolomorphicAction G Y) (c : ∀ s, Frame A s)
    (hc : ∀ s t, MDifferentiableOn 𝓘(ℂ,S.model) 𝓘(ℂ,H.model)
      ((c t).coord ∘ (c s).sec) ((c s).dom ∩ (c t).dom)) :
    let _ := i.action
    let C := i.source ha c
    let _ : C.Holomorphic := ⟨hc⟩
    let T := R.ambient C ha
    let u := i.fiberMap.induced C ha
    ∀ Φ : T.PrincipalField,
      (∀ (s : S.carrier) (v : S.model), ∃ b : H.model,
        mfderiv 𝓘(ℂ,H.model) 𝓘(ℂ,G.model) R.group 1 b = Φ.parameter s s v) →
    Function.Injective u ∧ Function.Surjective C.proj ∧
      MDifferentiable 𝓘(ℂ,S.model × Z.model) 𝓘(ℂ,S.model) C.proj ∧
      (∀ x, Function.Surjective (mfderiv 𝓘(ℂ,S.model × Z.model) 𝓘(ℂ,S.model) C.proj x)) ∧
      T.proj ∘ u = C.proj ∧
      MDifferentiable 𝓘(ℂ,S.model × Z.model) 𝓘(ℂ,S.model × Y.model) u ∧
      (∀ x, Function.Injective
        (mfderiv 𝓘(ℂ,S.model × Z.model) 𝓘(ℂ,S.model × Y.model) u x)) ∧
      (∀ (x : C.Space) (v : S.model), ∃ w, mfderiv 𝓘(ℂ,S.model × Z.model) 𝓘(ℂ,S.model)
        C.proj x w = 0 ∧ mfderiv 𝓘(ℂ,S.model × Z.model) 𝓘(ℂ,S.model × Y.model) u x w =
          (T.associatedObject Φ).theta (u x) v) := by
  let _ := i.action
  let C := i.source ha c
  let _ : C.Holomorphic := ⟨hc⟩
  exact fun Φ hΦ => ⟨i.fiberMap.injective C ha i.closed.injective,
    i.fiberMap.associatedHiggsSubfibration C ha i.immersion Φ hΦ⟩

omit [Nonempty Y.carrier] in
/-- The geometric conclusions of Proposition 5.19 in smooth frames.
No holomorphic structure on the principal reduction is required. -/
theorem flat (ha : HolomorphicAction G Y) (c : ∀ s, Frame A s)
    (Ω : PrincipalConnection D) (hΩ : R.Preserves Ω) :
    let _ := i.action
    let C := i.source ha c
    let T := R.ambient C ha
    let u := i.fiberMap.induced C ha
    Function.Injective u ∧ Function.Surjective C.proj ∧
      ContMDiff 𝓘(ℝ,S.model × Z.model) 𝓘(ℝ,S.model) ∞ C.proj ∧
      (∀ x, Function.Surjective (mfderiv 𝓘(ℝ,S.model × Z.model) 𝓘(ℝ,S.model) C.proj x)) ∧
      T.proj ∘ u = C.proj ∧
      ContMDiff 𝓘(ℝ,S.model × Z.model) 𝓘(ℝ,S.model × Y.model) ∞ u ∧
      (∀ x, Function.Injective
        (mfderiv 𝓘(ℝ,S.model × Z.model) 𝓘(ℝ,S.model × Y.model) u x)) ∧
      (∀ (x : C.Space) (v : S.model), ∃ w, mfderiv 𝓘(ℝ,S.model × Z.model) 𝓘(ℝ,S.model)
        C.proj x w = v ∧ mfderiv 𝓘(ℝ,S.model × Z.model) 𝓘(ℝ,S.model × Y.model) u x w =
          T.horizontalLift Ω (u x) v) := by
  let _ := i.action
  let C := i.source ha c
  exact ⟨i.fiberMap.injective C ha i.closed.injective,
    i.fiberMap.associatedFlatSubfibration C ha i.immersion Ω hΩ⟩

end StableFiber
end Reduction
end NonlinearBKNMorphism.Subfibrations.Associated
