import NonlinearBKNMorphism.Analysis.Bochner.MapEnergy
import NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric
import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicSubmersion
import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators

/-!
# Reduction of Proposition 3.1 to Remark 3.2 on a product

We construct the product bundle and its connection in arbitrary dimension.
The vertical kernel of the first projection is identified by the derivative
of the second projection. This identifies both derivatives of the graph
section with the two parts of the full map differential. The form pulled
back from the target induces the connection and its horizontal part is zero.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.MapEnergy

open Coupling Sections Graphs Graphs.Hamiltonian
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open scoped Manifold ContDiff

universe u

variable {B V : Type u} {M N : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace B M]
  [TopologicalSpace N] [ChartedSpace V N]

local instance prodCharts : ChartedSpace (B × V) (M × N) := prodChartedSpace B M V N

local notation "IM" => 𝓘(ℝ,B)
local notation "IN" => 𝓘(ℝ,V)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "TX" => TangentBundle IX (M × N)

theorem first_D (x : M × N) :
    Global.D (B × V) B Prod.fst x = ContinuousLinearMap.fst ℝ B V := by
  unfold Global.D
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

theorem second_D (x : M × N) :
    Global.D (B × V) V Prod.snd x = ContinuousLinearMap.snd ℝ B V := by
  unfold Global.D
  rw [modelWithCornersSelf_prod]
  exact mfderiv_snd

/-- The graph, regarded as a global smooth section of the first projection. -/
def graph (φ : C^∞⟮IM,M;IN,N⟯) : SmoothSection B V (@Prod.fst M N) where
  map x := (x,φ x)
  smooth := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk φ.contMDiff
  right _ := rfl

theorem graph_du (φ : C^∞⟮IM,M;IN,N⟯) (x : M) (v : B) :
    du (graph φ) x v = (v, Global.D B V φ x v) := by
  change Global.D B (B × V) (fun s => (s,φ s)) x v = _
  unfold Global.D
  rw [modelWithCornersSelf_prod]
  have h := mfderiv_prodMk (mdifferentiableAt_id (I := IM) (x := x))
    (φ.contMDiff.mdifferentiable (by simp) x)
  rw [mfderiv_id] at h
  exact DFunLike.congr_fun h v

section Connection

variable [IsManifold 𝓘(ℝ,B) ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N]

local instance realProduct : IsManifold IX ∞ (M × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IM) (I' := IN) (n := ∞) M N

private theorem smooth_vertical :
    ContMDiff (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (fun p : TX => (⟨p.1,(0,p.2.2)⟩ : TX)) := by
  let P (J : ModelWithCorners ℝ (B × V) (B × V)) : Prop :=
    ∀ [IsManifold J ∞ (M × N)],
      ContMDiff (ModelWithCorners.prod J IX) (ModelWithCorners.prod J IX) ∞
        (fun p : TangentBundle J (M × N) => (⟨p.1,(0,p.2.2)⟩ : TangentBundle J (M × N)))
  suffices h : P IX from h
  rw [modelWithCornersSelf_prod]
  intro _
  let z : TangentBundle IM M → TangentBundle IM M := fun p => ⟨p.1,0⟩
  have hz : ContMDiff (ModelWithCorners.prod IM IM) (ModelWithCorners.prod IM IM) ∞ z :=
    (Bundle.contMDiff_zeroSection ℝ (fun s : M => TangentSpace IM s)).comp (Bundle.contMDiff_proj _)
  have h := contMDiff_equivTangentBundleProd (I := IM) (I' := IN) (M := M) (M' := N) (n := ∞)
  have k := contMDiff_equivTangentBundleProd_symm (I := IM) (I' := IN)
    (M := M) (M' := N) (n := ∞)
  exact k.comp ((hz.comp h.fst).prodMk h.snd)

variable (B V M N) in
/-- The horizontal lift sends v to (v,0). Its complementary projection
is smooth by the tangent bundle equivalence for a product. -/
def trivialConnection : RealConnection B V (@Prod.fst M N) where
  smoothProjection := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  lift _ := LinearMap.inl ℝ B V
  right x b := DFunLike.congr_fun (first_D (B := B) (V := V) x) (b,0)
  smooth := by
    convert smooth_vertical (M := M) (N := N) (B := B) (V := V) using 1
    funext p
    have h : (mfderiv IX IM Prod.fst p.1 : B × V →L[ℝ] B) =
        ContinuousLinearMap.fst ℝ B V := first_D p.1
    simp only [bundleD,h]
    let v : B × V := p.2
    change (⟨p.1,v - (v.1,0)⟩ : TX) = _
    have e : v - (v.1,0) = (0,v.2) := Prod.ext (sub_self _) (sub_zero _)
    exact congrArg (fun w : B × V => (⟨p.1,w⟩ : TX)) e

end Connection

/-- The canonical identification of the vertical tangent space with
the target tangent space. The inverse is the second-factor inclusion. -/
def verticalEquiv (B V : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace B M] [ChartedSpace V N]
    (x : M × N) : verticalSpace B V Prod.fst x ≃ₗ[ℝ] V where
  toFun v := (show B × V from v.val).2
  invFun v := ⟨(0,v),DFunLike.congr_fun (first_D (V := V) (B := B) x) (0,v)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    apply Subtype.ext
    exact Prod.ext ((DFunLike.congr_fun (first_D (V := V) (B := B) x) v.val).symm.trans
      (show Global.D (B × V) B Prod.fst x v.val = 0 from v.property)).symm rfl
  right_inv _ := rfl

theorem verticalEquiv_D (x : M × N) (v : verticalSpace B V Prod.fst x) :
    verticalEquiv B V x v = Global.D (B × V) V Prod.snd x v.val :=
  (DFunLike.congr_fun (second_D (V := V) (B := B) x) v.val).symm

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  [IsManifold 𝓘(ℂ,B) 1 M] [IsManifold 𝓘(ℂ,V) 1 N]
  [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
  (φ : C^∞⟮𝓘(ℝ,B),M;𝓘(ℝ,V),N⟯)

local instance : IsManifold IM ∞ M := Graphs.realBaseSmooth B M
local instance : IsManifold IN ∞ N := Graphs.realBaseSmooth V N
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
attribute [local instance] realProduct

local instance : IsManifold 𝓘(ℂ,B × V) 1 (M × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,V)) (n := 1) M N

local notation "H" => trivialConnection B V M N

/-- The product bundle. The graph witnesses surjectivity even when M is empty. -/
def productBundle (φ : C^∞⟮IM,M;IN,N⟯) : ComplexFiberBundleOver B V (M × N) M N := by
  refine Suspension.HolomorphicSubmersion.bundle Prod.fst ?_
    (fun s => ⟨(s,φ s),rfl⟩) (H).smoothProjection ?_
  · rw [modelWithCornersSelf_prod]
    exact mdifferentiable_fst
  intro s
  let _ : ChartedSpace (B × V) (B × V) := chartedSpaceSelf _
  refine ⟨Set.univ, OpenPartialHomeomorph.refl _, Set.mem_univ s,
    isOpen_univ, ?_, ?_, fun _ _ => rfl, ?_, ?_⟩
  · simp
  · simp
  · intro t y
    exact (contMDiffOn_chart (I := IX) (x := (t,y)) (n := ∞)).mono (fun _ h => h.2)
  · intro t y
    exact (contMDiffOn_chart_symm (I := IX) (x := (t,y)) (n := ∞)).mono
      (fun _ h => ⟨h.1,h.2.1⟩)

local notation "Pφ" => productBundle φ
local notation "uφ" => graph φ

theorem verticalEquiv_J (x : M × N) (v : verticalSpace B V Prod.fst x) :
    verticalEquiv B V x ((Pφ).J x v) = rot V (verticalEquiv B V x v) := rfl

omit [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N] in
theorem graph_vertical (x : M) (v : B) :
    verticalEquiv B V ((uφ).map x) (realDerivative uφ H x v) = Global.D B V φ x v := by
  change (show B × V from (realDerivative uφ H x v).val).2 = _
  rw [realDerivative_apply, graph_du]
  exact sub_zero _

/-- The (1,0)-derivative of the graph is the complex-linear part of dφ. -/
theorem graph_partial (x : M) (v : B) :
    verticalEquiv B V ((uφ).map x) (partialReal Pφ uφ H x v) = partialMap φ x v := by
  change (2 : ℝ)⁻¹ • (verticalEquiv B V ((uφ).map x) (realDerivative uφ H x v) -
    rot V (verticalEquiv B V ((uφ).map x) (realDerivative uφ H x (Complex.I • v)))) = _
  rw [graph_vertical, graph_vertical]
  rfl

/-- The (0,1)-derivative of the graph is the conjugate-linear part of dφ. -/
theorem graph_dbar (x : M) (v : B) :
    verticalEquiv B V ((uφ).map x) (dbarReal Pφ uφ H x v) = dbarMap φ x v := by
  change (2 : ℝ)⁻¹ • (verticalEquiv B V ((uφ).map x) (realDerivative uφ H x v) +
    rot V (verticalEquiv B V ((uφ).map x) (realDerivative uφ H x (Complex.I • v)))) = _
  rw [graph_vertical, graph_vertical]
  rfl

/-- The complex structure obtained from the lift and the vertical complex
structure is the ordinary product complex structure. -/
theorem product_inducedJ (x : M × N) (v : B × V) :
    (inducedJ Pφ H).J x v = (Complex.I • v : B × V) := by
  change splitJ Pφ H x v = _
  rw [splitJ_apply Pφ H x v]
  let b := bundleD (B := B) (V := V) Prod.fst x v
  change Complex.I • (v - (b,0)) + (Complex.I • b,0) = Complex.I • v
  rw [smul_sub, show Complex.I • (b,(0 : V)) = (Complex.I • b,0) from
    Prod.ext rfl (smul_zero _),sub_add_cancel]

variable {Ω : Subfibrations.TwoForm B M} {η : Subfibrations.TwoForm V N}
  (hΩ : Subfibrations.Hermitian (baseComplex B M) Ω)
  (hη : Subfibrations.Hermitian (baseComplex V N) η)
  (hc : Subfibrations.ClosedTwo η)

local notation "ΩX" => Subfibrations.pullTwo (B × V) (@Prod.snd M N) η
local notation "W" => (fun x => bilinear (Global.val ΩX x))

section
omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  [IsManifold 𝓘(ℂ,B) 1 M] [IsManifold 𝓘(ℂ,V) 1 N]
  [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]

theorem productForm_apply (x : M × N) (v w : B × V) :
    Global.val ΩX x ![v,w] = Global.val η x.2 ![v.2,w.2] := by
  rw [Global.val_pull, second_D]
  rfl

theorem smooth_second : ContMDiff IX IN ∞ (@Prod.snd M N) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

end

omit [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N] in
/-- The horizontal lift annihilates the full form, including its
restriction to two horizontal arguments. -/
theorem horizontal_zero (x : M × N) (a : B) (v : B × V) :
    W x ((H).lift x a) v = 0 := by
  change Global.val ΩX x ![(a,0),v] = 0
  rw [productForm_apply]
  exact (Global.val η x.2).map_coord_zero 0 rfl

/-- Restrict the pullback of the target Kähler form. Closedness of the
target enters only in realizing a fiberwise Kähler metric. -/
def productMetric
    (hη : Subfibrations.Hermitian (baseComplex V N) η)
    (hc : Subfibrations.ClosedTwo η) : FiberwiseKahlerMetric Pφ := by
  refine Subfibrations.RestrictedMetric.fiberMetric Pφ ΩX
    (Subfibrations.SmoothTwo.pull smooth_second hη.1)
    (Subfibrations.ClosedTwo.pull smooth_second hc) ?_ ?_
  · intro x v w
    refine (productForm_apply (η := η) x (show B × V from ((Pφ).J x v).val)
      ((Pφ).J x w).val).trans (Eq.trans ?_ (productForm_apply (η := η) x
      (show B × V from v.val) w.val).symm)
    exact hη.2.1 x.2 (verticalEquiv B V x v) (verticalEquiv B V x w)
  · intro x v hv
    refine lt_of_lt_of_eq ?_ (productForm_apply (η := η) x (show B × V from v.val)
      ((Pφ).J x v).val).symm
    exact hη.2.2 ⟨x.2,verticalEquiv B V x v⟩ ((map_ne_zero_iff _ (verticalEquiv B V x).injective).2 hv)

local notation "g" => productMetric φ hη hc

theorem induces : Induces g H W where
  alternating x := alt (Global.val ΩX x)
  restricts _ _ _ := rfl
  orthogonal x a v := horizontal_zero (η := η) x a v.val

theorem graph_horizontal : horizontalForm (P := Pφ) uφ H W = 0 := by
  funext x a b
  exact horizontal_zero (η := η) ((uφ).map x) a ((H).lift ((uφ).map x) b)

theorem graph_pull (x : M) :
    sectionForm (P := Pφ) uφ W x = (fun a b => Global.val (Subfibrations.pullTwo B φ η) x ![a,b]) := by
  funext a b
  change Global.val ΩX ((uφ).map x) ![du uφ x a,du uφ x b] = _
  rw [graph_du, graph_du]
  exact (productForm_apply (η := η) ((uφ).map x)
    (a,Global.D B V φ x a) (b,Global.D B V φ x b)).trans (Global.val_pull φ η x a b).symm

open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216

local notation "Aφ" => RealConnection.quotientPartial Pφ H
local notation "Dφ" => RealConnection.quotientDbar Pφ H
local notation "eΩ" => unitaryFrame Ω hΩ

/-- The same identification on the quotient-defined ∂ operator. -/
theorem graph_partialOp (x : M) (v : B) :
    verticalEquiv B V ((uφ).map x) (realRepresentative (P := Pφ) ((uφ).map x)
      (partialOp Pφ uφ Aφ x v)) = partialMap φ x v := by
  rw [partialOp_real Pφ uφ H Aφ (RealConnection.inducesPartial Pφ H),
    realRepresentative_graph10]
  exact graph_partial φ x v

/-- The same identification on the quotient-defined ∂̄ operator. -/
theorem graph_dbarOp (x : M) (v : B) :
    verticalEquiv B V ((uφ).map x) (realRepresentative (P := Pφ) ((uφ).map x)
      (dbar Pφ uφ Dφ x ⟨incl01 v,v,rfl⟩)) = dbarMap φ x v := by
  rw [dbar_real Pφ uφ H Dφ (RealConnection.inducesDbar Pφ H),
    realRepresentative_graph10]
  exact graph_dbar φ x v

/-- The vertical identification preserves the two Hermitian metrics. -/
theorem metric_vertical (x : M × N) (v : (Pφ).T10 x) :
    verticalNormSq g x v =
      let w := verticalEquiv B V x (realRepresentative (P := Pφ) x v)
      (baseMetric η hη).form x.2 w w :=
  let r := realRepresentative (P := Pφ) x v
  productForm_apply (η := η) x (show B × V from r.val) ((Pφ).J x r).val

theorem graph_partial_energy (x : M) :
    partialOpSq g uφ Aφ (eΩ x) x = squaredNorm hΩ hη x (φ x) (partialMap φ x) := by
  unfold partialOpSq squaredNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [metric_vertical]
  dsimp only
  rw [graph_partialOp]
  rfl

theorem graph_dbar_energy (x : M) :
    dbarOpSq g uφ Dφ (eΩ x) x = squaredNorm hΩ hη x (φ x) (dbarMap φ x) := by
  unfold dbarOpSq squaredNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [metric_vertical]
  dsimp only
  rw [graph_dbarOp]
  rfl

include hc in
/-- Apply Proposition 3.1 to the product graph and obtain exactly the
identity of Remark 3.2, including the normalization of both norms. -/
theorem pointwise_map_identity_of_graph (x : M) :
    squaredNorm hΩ hη x (φ x) (partialMap φ x) - squaredNorm hΩ hη x (φ x) (dbarMap φ x) =
      traceForm hΩ (Subfibrations.pullTwo B φ η) x := by
  have h := nonlinearBKN g uφ H W Aφ Dφ (RealConnection.inducesPartial Pφ H)
    (RealConnection.inducesDbar Pφ H) (induces φ hη hc) x (eΩ x)
  rw [graph_partial_energy, graph_dbar_energy, graph_horizontal, Pi.zero_apply, sub_zero,
    graph_pull] at h
  exact h

end NonlinearBKNMorphism.Bochner.MapEnergy
