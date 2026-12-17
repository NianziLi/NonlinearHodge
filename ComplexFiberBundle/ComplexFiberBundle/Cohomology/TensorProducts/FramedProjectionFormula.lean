import ComplexFiberBundle.Cohomology.Sheaves.BaseHolomorphicScalarRing

/-! # The projection formula on a holomorphically framed base open -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
open CategoryTheory TopologicalSpace
open scoped Manifold TensorProduct
namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault HolomorphicFrames

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

abbrev frameBaseMap : TopCat.of X ⟶ TopCat.of S :=
  TopCat.ofHom ⟨f, continuous_iff_continuousAt.mpr (fun x => (k.holomorphic x).continuousAt)⟩

local notation "df" => TangentSequence.projection (E := E) (B := B) f
abbrev framePreimage (O : Opens S) : Opens X := (Opens.map (frameBaseMap k)).obj O

local notation "pre" => framePreimage k

/-- The holomorphic vertical fields on X, tested in total tangent frames. -/
def verticalFields : TangentSheaves.RegularSections (X := TopCat.of X) (fun x => LinearMap.ker (df x)) :=
  (regularSections (E := E) k.totalFrame).comap (fun x => (LinearMap.ker (df x)).subtype.toAddMonoidHom)

variable (O : Opens S) (n : ℕ)

/-- A finite tangent frame on the base open whose pulled-back columns and rows are holomorphic. -/
structure BaseTangentFrame where
  basis (s : O) : Module.Basis (Fin n) ℂ (TangentSpace 𝓘(ℂ,B) s.val)
  columns (i : Fin n) : Regular (E := E) k.baseFrame
    (fun x : pre O => basis ⟨f x.val,x.property⟩ i)
  rows (i : Fin n) : Regular (E := E) (dualFrames k.baseFrame)
    (fun x : pre O => (basis ⟨f x.val,x.property⟩).coord i)

variable {O n}

namespace BaseTangentFrame

local notation "HomSec" => k.holomorphicSequence.coefficient.sections (pre O)
local notation "VecSec" => k.verticalFields.sections (pre O)
local notation "R" => ↥(holomorphicScalars B O)

variable {k} (b : BaseTangentFrame k O n)

def column (a : HomSec) (i : Fin n) : VecSec :=
  ⟨fun x => a.val x (b.basis ⟨f x.val,x.property⟩ i),
    regular_eval k.totalFrame k.baseFrame (a := fun x => TangentSheaves.inclusionAt df x.val (a.val x))
      a.property (b.columns i)⟩

private def term (v : Fin n → VecSec) (i : Fin n) : HomSec :=
  ⟨fun x => ((b.basis ⟨f x.val,x.property⟩).coord i).smulRight ((v i).val x),
    regular_rankOne k.totalFrame k.baseFrame (a := fun x => ((v i).val x).val) (b.rows i) (v i).property⟩

def assemble (v : Fin n → VecSec) : HomSec := ∑ i, b.term v i

private def evalAt (x : pre O) (w : TangentSpace 𝓘(ℂ,B) (f x.val)) :
    HomSec →+ LinearMap.ker (df x.val) where
  toFun a := a.val x w
  map_zero' := rfl
  map_add' _ _ := rfl

theorem assemble_apply (v : Fin n → VecSec) (x : pre O) (w : TangentSpace 𝓘(ℂ,B) (f x.val)) :
    (b.assemble v).val x w = ∑ i, (b.basis ⟨f x.val,x.property⟩).repr w i • (v i).val x := by
  change evalAt (k := k) x w (∑ i, b.term v i) = _
  rw [map_sum]
  rfl

/-- Holomorphic vertical-valued Hom sections are exactly tuples of holomorphic vertical fields. -/
def columnsEquiv : HomSec ≃+ (Fin n → VecSec) where
  toFun := b.column
  invFun := b.assemble
  left_inv a := by
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro w
    rw [b.assemble_apply]
    change (∑ i, (b.basis _).repr w i • a.val x (b.basis _ i)) = _
    simp only [← map_smul, ← map_sum, Module.Basis.sum_repr]
  right_inv v := by
    funext i
    apply Subtype.ext
    funext x
    change (b.assemble v).val x (b.basis _ i) = _
    rw [b.assemble_apply]
    simp [Finsupp.single_apply, ite_smul]
  map_add' _ _ := rfl

variable (k O) in
instance fieldSectionModule : Module R VecSec :=
  sectionModule (frameBaseMap k) k.verticalFields O (fun a s =>
    regular_smul_pull (frameBaseMap k) k.totalFrame k.holomorphic a (s := fun x => (s.val x).val) s.property)

variable (k O) in
instance homSectionModule : Module R HomSec :=
  sectionModule (frameBaseMap k) k.holomorphicSequence.coefficient O (fun a s =>
    regular_smul_pull (frameBaseMap k) (homFrames k.baseFrame k.totalFrame) k.holomorphic a
      (s := fun x => TangentSheaves.inclusionAt df x.val (s.val x)) s.property)

def columnsLinearEquiv : HomSec ≃ₗ[R] (Fin n → VecSec) :=
  { b.columnsEquiv with map_smul' := fun _ _ => rfl }

/-- Algebraic contraction in a finite free frame. -/
def finiteFreeContraction (R' N : Type*) [CommRing R'] [AddCommGroup N] [Module R' N] (m : ℕ) :
    Module.Dual R' (Fin m → R') ⊗[R'] N ≃ₗ[R'] (Fin m → N) :=
  dualTensorHomEquivOfBasis (Pi.basisFun R' (Fin m)) ≪≫ₗ
    ((Pi.basisFun R' (Fin m)).constr R').symm

/-- Finite-frame projection formula over the ring of holomorphic functions on O.
The first tensor factor consists of base one-form coefficients in the dual frame. -/
def projectionFormula :
    Module.Dual R (Fin n → R) ⊗[R] VecSec ≃ₗ[R] HomSec :=
  finiteFreeContraction R VecSec n ≪≫ₗ b.columnsLinearEquiv.symm

theorem column_projectionFormula (t : Module.Dual R (Fin n → R) ⊗[R] VecSec) (i : Fin n) :
    b.column (b.projectionFormula t) i =
      dualTensorHom R (Fin n → R) VecSec t (Pi.basisFun R (Fin n) i) := by
  change b.columnsLinearEquiv (b.columnsLinearEquiv.symm _) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Change of tangent frame acts by the usual base-dependent transition coefficients. -/
theorem changeFrame (c : BaseTangentFrame k O n) (a : HomSec) (j : Fin n) (x : pre O) :
    (c.column a j).val x =
      ∑ i, (b.basis ⟨f x.val,x.property⟩).repr (c.basis ⟨f x.val,x.property⟩ j) i •
        (b.column a i).val x := by
  change a.val x (c.basis _ j) = ∑ i, _ • a.val x (b.basis _ i)
  simp only [← map_smul, ← map_sum, Module.Basis.sum_repr]

def restrict {D : Opens S} (h : D ≤ O) : BaseTangentFrame k D n where
  basis s := b.basis ⟨s.val,h s.property⟩
  columns i := regular_restrict k.baseFrame (U' := pre D) (U := pre O)
    (fun _ hy => h hy) _ (b.columns i)
  rows i := regular_restrict (dualFrames k.baseFrame) (U' := pre D) (U := pre O)
    (fun _ hy => h hy) _ (b.rows i)

theorem column_restrict {D : Opens S} (h : D ≤ O) (a : HomSec) (i : Fin n) :
    (b.restrict h).column (k.holomorphicSequence.coefficient.presheaf.map
      (homOfLE (show pre D ≤ pre O from fun _ hy => h hy)).op a) i =
      k.verticalFields.presheaf.map (homOfLE (show pre D ≤ pre O from fun _ hy => h hy)).op
        (b.column a i) := rfl

end BaseTangentFrame
end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
