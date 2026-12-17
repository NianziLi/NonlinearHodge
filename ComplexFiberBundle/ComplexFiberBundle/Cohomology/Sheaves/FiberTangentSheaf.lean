import ComplexFiberBundle.Geometry.ComplexBundles.FiberTangentGeometry
import ComplexFiberBundle.Cohomology.KodairaSpencer.KodairaSpencer

/-! # Kodaira–Spencer in the holomorphic tangent sheaf of the actual fiber -/

noncomputable section

open CategoryTheory TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
open CoverDolbeault

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} {k : Atlas (E := E) (B := B) f U V}
variable (s : S) (anchor : Atlas.Fiber f s)
local notation "F" => TopCat.of (Atlas.Fiber f s)

abbrev SliceTangent (x : Atlas.Fiber f s) :=
  letI := k.fiberChartedSpace s
  TangentSpace 𝓘(ℂ,V) x

/-- Global and local vector fields of the fiber, transported by the
differential of inclusion. The coordinate criterion below identifies this
predicate independently using the derivatives of the slice charts. -/
def sliceTangentSections (hinv : k.InverseHolomorphic) :
    TangentSheaves.RegularSections (X := F) (SliceTangent (k := k) s) :=
  (fiberTangentSequence (k := k) s anchor).vertical.comap
    (fun x => (k.fiberTangentEquiv s hinv x).toLinearEquiv.toAddEquiv.toAddMonoidHom)

def sliceTangentSheafIso (hinv : k.InverseHolomorphic) :
    (sliceTangentSections s anchor hinv).sheaf ≅
      (fiberTangentSequence (k := k) s anchor).vertical.sheaf :=
  (fiberTangentSequence (k := k) s anchor).vertical.comapIso
    (fun x => (k.fiberTangentEquiv s hinv x).toLinearEquiv.toAddEquiv)

/-- A field is holomorphic exactly when it has complex-differentiable
components in every slice chart, with the actual manifold derivatives
of the charts acting on the field. -/
theorem sliceTangentSections_iff (hinv : k.InverseHolomorphic) {O : Opens F}
    (a : (x : O) → SliceTangent (k := k) s x.val) :
    (sliceTangentSections s anchor hinv).pred a ↔
      ∀ (x : O) (i : {j : ι // s ∈ (k.base j).source}),
      x.val.val ∈ U.U i.val →
      ∃ g : V → V, DifferentiableAt ℂ g ((k.chart i.val x.val.val).2) ∧
        ∃ (D : Opens F) (_ : x.val ∈ D) (l : D ≤ O)
          (_ : ∀ y : D, y.val.val ∈ U.U i.val),
          ∀ y : D, letI := k.fiberChartedSpace s
                   g ((k.chart i.val y.val.val).2) =
                     mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) (k.fiberChart s i.val anchor i.property) y.val
                       (a ⟨y.val, l y.property⟩) := by
  let := k.fiberChartedSpace s
  constructor
  · intro ha x i hx
    obtain ⟨G, hG, D, hd, l, j, hg⟩ := ha x i hx
    refine ⟨fun z => (G z).2, hG.snd, D, hd, l, fun y => j y.property, ?_⟩
    intro y
    rw [(k.fiberChart_derivative s hinv y.val anchor i.val i.property (j y.property)).mfderiv]
    exact congrArg Prod.snd (hg y)
  · intro ha x i hx
    obtain ⟨g, hg, D, hd, l, j, h⟩ := ha x i hx
    refine ⟨fun z => (0, g z), (differentiableAt_const (0 : B)).prodMk hg,
      D, hd, l, (fun y hy => j ⟨y, hy⟩), ?_⟩
    intro y
    let u := k.fiberTangentEquiv s hinv y.val (a ⟨y.val, l y.property⟩)
    change (0, g ((k.chart i.val y.val.val).2)) =
      k.totalD i.val ⟨y.val.val, j y⟩ u.val
    refine Prod.ext ?_ ?_
    · change 0 = (k.totalD i.val ⟨y.val.val, j y⟩ u.val).1
      erw [k.base_block, u.property, map_zero]
    · have he := h y
      rw [(k.fiberChart_derivative s hinv y.val anchor i.val i.property (j y)).mfderiv] at he
      exact he

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} F) :=
  SheafComparison.standardHasExt F

/-- Functoriality in the coefficient sheaf identifies the cohomology of
the vertical tangent with that of intrinsic holomorphic vector fields. -/
def toSliceTangentH1 (hinv : k.InverseHolomorphic) :
    Sheaf.H.{u+1} (fiberTangentSequence (k := k) s anchor).vertical.sheaf 1 ≃+
      Sheaf.H.{u+1} (sliceTangentSections s anchor hinv).sheaf 1 :=
  ((CategoryTheory.Abelian.extFunctorObj (SheafComparison.IntegerSheaf.{u,u} F) 1).mapIso
    (sliceTangentSheafIso s anchor hinv).symm).addCommGroupIsoToAddEquiv

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] (C : Calculus k)

def intrinsicKodairaSpencerAt (v : TangentSpace 𝓘(ℂ,B) s) :
    Sheaf.H.{u+1} (sliceTangentSections s anchor C.inverseHol).sheaf 1 :=
  toSliceTangentH1 s anchor C.inverseHol (C.kodairaSpencerAt s anchor v)

theorem intrinsicKodairaSpencerAt_eq_zero
    (smooth : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol)
    (nabla : C.PureConnection) (relative : C.RelativelyHolomorphic nabla)
    (v : TangentSpace 𝓘(ℂ,B) s) :
    C.intrinsicKodairaSpencerAt s anchor v = 0 := by
  unfold intrinsicKodairaSpencerAt
  rw [C.kodairaSpencerAt_eq_zero s anchor smooth nabla relative v, map_zero]

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
