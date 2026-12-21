import NonlinearBKNMorphism.Geometry.Correspondence.AdaptedCoordinates

/-!
# The discrete-fiber presentation

In complex fiber dimension zero all vertical fields and test functions
vanish. The horizontal Lie algebra consists of a base vector and its
independent conjugate-type partner. Its symbol is injective.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

namespace DiscreteFiber

/-- The abelian Lie algebra of constant horizontal symbols. -/
def Symbols (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B] := ULift.{j} (B × antiSpace B)

namespace Symbols

instance : LieRing (Symbols.{u,j} B) where
  toAddCommGroup := (inferInstance : AddCommGroup (ULift.{j} (B × antiSpace B)))
  bracket _ _ := (0 : ULift.{j} (B × antiSpace B))
  add_lie _ _ _ := (zero_add (0 : ULift.{j} (B × antiSpace B))).symm
  lie_add _ _ _ := (zero_add (0 : ULift.{j} (B × antiSpace B))).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (zero_add (0 : ULift.{j} (B × antiSpace B))).symm

instance : LieAlgebra ℂ (Symbols.{u,j} B) where
  toModule := (inferInstance : Module ℂ (ULift.{j} (B × antiSpace B)))
  lie_smul r _ _ := (show r • (0 : ULift.{j} (B × antiSpace B)) = 0 by simp).symm

instance : Module ℝ (Symbols.{u,j} B) := (inferInstance : Module ℝ (ULift.{j} (B × antiSpace B)))

instance : IsScalarTower ℝ ℂ (Symbols.{u,j} B) :=
  (inferInstance : IsScalarTower ℝ ℂ (ULift.{j} (B × antiSpace B)))

def first : Symbols.{u,j} B →ₗ[ℝ] B :=
  (LinearMap.fst ℝ B (antiSpace B)).comp ULift.moduleEquiv.toLinearMap

def A : B →ₗ[ℂ] Symbols.{u,j} B :=
  ULift.moduleEquiv.symm.toLinearMap.comp (LinearMap.inl ℂ B (antiSpace B))

def D : B →ₗ⋆[ℂ] Symbols.{u,j} B :=
  ULift.moduleEquiv.symm.toLinearMap.comp ((LinearMap.inr ℂ B (antiSpace B)).comp baseBar)

def symbol (v : Symbols.{u,j} B) : B × B :=
  ((ULift.down v).1,vr (ULift.down v).2.val)

omit [FiniteDimensional ℂ B] in
theorem symbol_eq_zero {v : Symbols.{u,j} B} (h : symbol v = 0) : v = 0 := by
  obtain ⟨⟨a,b⟩⟩ := v
  have ha : a = 0 := congrArg Prod.fst h
  have hb : vr b.val = 0 := congrArg Prod.snd h
  have he : b = baseBar (vr b.val) := by
    apply Subtype.ext
    obtain ⟨w,hw⟩ := b.property
    rw [← hw]
    rfl
  rw [hb,map_zero] at he
  exact congrArg ULift.up (Prod.ext ha he)

omit [FiniteDimensional ℂ B] in
theorem bracket_zero (a b : Symbols.{u,j} B) : ⁅a,b⁆ = 0 := rfl

omit [FiniteDimensional ℂ B] in
theorem first_real (a : B) : first.{u,j} (real A D a) = a := by
  change a + 0 = a
  exact add_zero a

end Symbols

variable [Subsingleton F]

def patch : FieldChart B F (Symbols.{u,j} B) F where
  act := 0
  value := 0
  coord := 0
  domain := Set.univ
  coordinate _ _ := Subsingleton.elim _ _

def atlas : FieldAtlas B F (Symbols.{u,j} B) F PUnit.{j+1} where
  patch _ := patch
  functions _ _ _ := Subsingleton.elim _ _
  symbol := Symbols.symbol
  faithful _ h _ := Symbols.symbol_eq_zero h
  abelian _ _ := rfl
  action _ _ _ _ _ := Subsingleton.elim _ _

variable (c : AdaptedCoordinates (P := P) H x U ι)

def presentation (g : FiberwiseKahlerMetric P) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (c : AdaptedCoordinates (P := P) H x U ι) :
    Presentation g H θ θbar x F (Symbols.{u,j} B) F PUnit.{j+1} where
  atlas := atlas
  index := PUnit.unit
  point := c.point
  mem := Set.mem_univ _
  frame := c.frame
  differential := c.coordinates
  vertical := c.vertical
  A := Symbols.A
  D := Symbols.D
  first _ := rfl
  second _ := rfl
  horizontal b := Prod.ext ((c.projection _).trans (H.right x b)) (Subsingleton.elim _ _)
  k := ⊥
  totallyReal _ hz _ := hz
  parallel _ _ _ := Submodule.zero_mem _
  U := 0
  phi := 0
  psi := 0
  adapted b := by
    change (0 : Symbols.{u,j} B) = 0 + Complex.I • (- (0 : Symbols.{u,j} B))
    rw [neg_zero,smul_zero,add_zero]
  conjugate b := by
    change (0 : Symbols.{u,j} B) = -(0 : Symbols.{u,j} B) + Complex.I • (- (0 : Symbols.{u,j} B))
    rw [neg_zero,smul_zero,add_zero]
  symbol_phi _ := rfl
  symbol_psi _ := rfl
  higgs _ := Subsingleton.elim _ _
  bar _ := Subsingleton.elim _ _
  ham := ⊥
  inclusion := le_rfl
  closed _ _ _ _ := Submodule.zero_mem _
  curvature _ _ := Submodule.zero_mem _
  comoment := 0
  equivariant a _ b _ := by
    have he : c.frame.symm ((patch (B := B)).coeff a c.point) = 0 := by
      apply c.frame.injective
      exact Subsingleton.elim _ _
    have hz : realVertical P x 0 = 0 := Subtype.ext rfl
    change 0 = g.omegaRel.form x (realVertical P x (c.frame.symm ((patch (B := B)).coeff a c.point))) _
    rw [he,hz,map_zero]
    rfl

theorem flat : (presentation g θ θbar c).Flat := by
  intro _ _ _ _ _
  exact Subsingleton.elim _ _

theorem higgs : (presentation g θ θbar c).Higgs := by
  intro _ _ _ _ _
  exact Subsingleton.elim _ _

end DiscreteFiber

end NonlinearBKNMorphism.Graphs.Hamiltonian
