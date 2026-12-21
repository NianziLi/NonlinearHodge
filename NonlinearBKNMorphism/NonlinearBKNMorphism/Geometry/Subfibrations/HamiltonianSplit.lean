import NonlinearBKNMorphism.Geometry.Subfibrations.CanonicalDegree
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ConnectionTwo

/-!
# The split tangential degree under Assumption 4.2(1)

Only an individual Hamiltonian potential on a single fiber is needed.
In a smooth trivialization it can be made constant in the base direction.
Neither compatibility of the choices for different fibers nor a linear
or equivariant choice of potentials is used. The inducing two-form for
the split metric is constructed from the given relative Kähler metric.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]

namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

open GeometricData

/-- (1,0) fields on a fixed fiber. No dependence on a base parameter
is required. -/
abbrev FiberField (P : ComplexFiberBundleOver B V X S Y) (s : S) :=
  (x : {x : X // P.f x = s}) → P.T10 x.val

/-- Hamiltonianity on the fiber, expressed in one smooth trivialization.
The vector argument runs over the entire vertical tangent space at x. -/
def HamiltonianOnFiber (g : FiberwiseKahlerMetric P) (s : S) (Z : FiberField P s) : Prop :=
  ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)), s ∈ U ∧
    SmoothTrivialization (B := B) (V := V) P.f U e ∧
    ∃ h : Y → ℝ, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ h ∧
    ∀ (x : X) (hx : P.f x = s) (v : verticalSpace B V P.f x),
      D V ℝ h (e x).2 (D (B × V) V (fun z => (e z).2) x v.val) =
        -g.omegaRel.form x (realVertical P x (Z ⟨x,hx⟩)) v

/-- Assumption 4.2(1), with K the given family of real generators.
The proof only uses the indicated inclusion of sets. -/
def HamiltonianInclusion (g : FiberwiseKahlerMetric P) (K : ∀ s, Set (FiberField P s)) : Prop :=
  ∀ s Z, Z ∈ K s → HamiltonianOnFiber g s Z

/-- The defining real and imaginary parts of the conjugate pair as
fields along each fiber, with the minus sign on the real part. -/
def ConjugatePair (K : ∀ s, Set (FiberField P s)) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) : Prop :=
  ∀ s b, ∃ X₀ Y₀ : FiberField P s, X₀ ∈ K s ∧ Y₀ ∈ K s ∧
    ∀ y : {x : X // P.f x = s}, θ.field y.val b = X₀ y + Complex.I • Y₀ y ∧
      θbar y.val (baseBar b) = -X₀ y + Complex.I • Y₀ y

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {K : ∀ s, Set (FiberField P s)}
    (hs : SmoothConjugateField P θbar)
    (hk : HamiltonianInclusion g K)
    (hc : ConjugatePair K θ θbar)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

theorem HamiltonianOnFiber.extend {s : S} {Z : FiberField P s}
    (hz : HamiltonianOnFiber g s Z) :
    ∃ h : X → ℝ, ∀ (x : X) (hx : P.f x = s),
      ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ h x ∧
        ∀ v : verticalSpace B V P.f x,
          D (B × V) ℝ h x v.val = -g.omegaRel.form x (realVertical P x (Z ⟨x,hx⟩)) v := by
  obtain ⟨U,e,hs,tr,h,hh,he⟩ := hz
  let t := fun x => (e x).2
  refine ⟨h ∘ t,fun x hx => ?_⟩
  have hx' : x ∈ e.source := by rw [tr.source_eq,Set.mem_preimage,hx];exact hs
  have ht : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) ∞ t x :=
    (RelativeCover.smooth_second tr).contMDiffAt (e.open_source.mem_nhds hx')
  refine ⟨(hh _).comp x ht,fun v => ?_⟩
  have hd := mfderiv_comp x ((hh (t x)).mdifferentiableAt (by simp))
    (ht.mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun hd v.val).trans (he x hx v)

variable {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

include hk hc ind in
/-- The Hamiltonian condition used in the tangential Stokes calculation
follows from the inclusion and the definition of a conjugate pair. -/
theorem fiberHamiltonian_of_inclusion : FiberHamiltonian (I₀) (θ₀) (A₀) Ω := by
  intro s b
  let a := Complex.I • (b + b)
  obtain ⟨X₀,Y₀,hx,_,he⟩ := hc s a
  obtain ⟨h,hh⟩ := (hk s X₀ hx).extend
  refine ⟨h,fun x hx => ⟨(hh x hx).1,fun v => ?_⟩⟩
  let y : {x : X // P.f x = s} := ⟨x,hx⟩
  have hi : intrinsic θ θbar x a = X₀ y := by
    change intrinsic θ θbar y.val a = X₀ y
    rw [intrinsic,(he y).1,(he y).2]
    module
  have hr : realField θ θbar a x = (realVertical P x (X₀ y)).val :=
    congrArg (fun z => (realVertical P x z).val) hi
  rw [rotated_shift,hr]
  exact ((hh x hx).2 v).trans (congrArg Neg.neg (ind.restricts x _ v).symm)

local instance singleFiberSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance singleFiberBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance singleFiberBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance singleFiberFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

variable {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × W) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)

include ind in
/-- The split metric only sees the relative form, even when the ambient
extension or its horizontal distribution changes. -/
theorem splitForm_eq_connection (R' : RealConnection B V P.f) :
    H.splitForm Ω η l = H.splitForm (connectionTwo g R') η l := by
  funext x
  change val (H.splitForm Ω η l) x = val (H.splitForm (connectionTwo g R') η l) x
  apply two_ext
  intro v w
  let u (v : B × W) : verticalSpace B V P.f (F.u x) :=
    ⟨F.du x (H.projection x v), (F.project x _).trans (H.vertical x v)⟩
  rw [H.split_apply,H.split_apply,val_pull,val_pull]
  exact congrArg (· + _) ((ind.restricts _ (u v) (u w)).trans
    ((connectionTwo_induces g R').restricts _ (u v) (u w)).symm)

omit [IsScalarTower ℝ ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T] in
theorem projection_injective_of_finrank_zero (hk : Module.finrank ℂ W = 0) (x : T) :
    Function.Injective (F.π x) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_prod,hk,add_zero])).mpr (F.onto x)

theorem splitForm_zero_dim (hk : Module.finrank ℂ W = 0) :
    H.splitForm Ω η l = l • pullTwo (B × W) (P.f ∘ F.u) η := by
  have he : H.verticalForm (pullTwo (B × W) F.u Ω) = 0 := by
    funext x
    change val (H.verticalForm (pullTwo (B × W) F.u Ω)) x = 0
    apply two_ext
    intro v w
    have hv : H.projection x v = 0 :=
      projection_injective_of_finrank_zero (F := F) hk x ((H.vertical x v).trans (map_zero _).symm)
    rw [H.verticalForm_apply,hv]
    exact (val (pullTwo (B × W) F.u Ω) x).map_coord_zero 0 rfl
  rw [PureLift.splitForm,he,zero_add]

omit [IsManifold 𝓘(ℂ,B × W) 1 T] in
/-- Relative dimension zero gives pointwise vanishing in every frame. -/
theorem thetaTrace_zero_dim (hk : Module.finrank ℂ W = 0) (α : HiggsTensor P)
    (A : Horizontal P) {n : ℕ} (f : T → Module.Basis (Fin n) ℂ (B × W)) (x : T) :
    F.thetaTrace α A (verticalModel g) f x = 0 := by
  let J := F.jet α A (verticalModel g) x
  have hz (v : F.Space x) : J.tangent.starProjection v = 0 := by
    obtain ⟨w,hw,he⟩ := (J.tangent_iff _).mp (J.tangent.starProjection_apply_mem v)
    have h : w = 0 := projection_injective_of_finrank_zero (F := F) hk x (hw.trans (map_zero _).symm)
    rw [← he,h,map_zero]
  unfold thetaTrace
  simp only [show ∀ v, (F.jet α A (verticalModel g) x).tangent.starProjection v = 0 from hz,
    sub_self, Finset.sum_const_zero]

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]

local notation "a₀" => Module.finrank ℂ (B × W)
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W

local notation "Z₀" => F.slice_of_induces ind hΩ

include hk hc in
/-- Vanishing with a given inducing form and only single-fiber
Hamiltonians. -/
theorem thetaDegree_of_inclusion (hl : 0 < l) :
    let G := H.splitForm Ω η l
    let hG := H.hermitian_of_induces ind hΩ hη hl
    (∫ x, F.thetaTrace (θ₀) (A₀) (verticalModel g) (unitaryFrame G hG) x / (a₀ : ℝ)
      ∂wedgeVolume G hG) = 0 := by
  let hG := H.hermitian_of_induces ind hΩ hη hl
  exact thetaDegree_zero hη hG
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    (Z₀) (F.slice_of_induces_hol ind hΩ) (closed_slice ind hΩ (Z₀))
    (fun _ => fiberHamiltonian_of_inclusion hs hk hc ind)
    (bundle_continuousData P R θ θbar hs (Graphs.continuousForm_of_smooth hΩ))
    _ (unitaryFrame_spec _ hG) hl

include hk hc in
/-- Lemma 5.23. The relative Kähler metric supplies the vertical form.
The chosen pure lift and the positive scale determine a Hermitian
metric with vanishing tangential Higgs degree. -/
theorem thetaDegree_split (hl : 0 < l) :
    let G := H.splitForm (connectionTwo g R) η l
    let hG := H.hermitian_of_induces (connectionTwo_induces g R)
      (connectionTwo_smooth g R) hη hl
    (∫ x, F.thetaTrace (θ₀) (A₀) (verticalModel g) (unitaryFrame G hG) x / (a₀ : ℝ)
      ∂wedgeVolume G hG) = 0 :=
  thetaDegree_of_inclusion hs hk hc (connectionTwo_induces g R)
    (connectionTwo_smooth g R) H hη hl

include hk hc hζ in
/-- Remark 5.24 with Assumption 4.2(1) and any fixed inducing form. -/
theorem degree_independent_of_inclusion
    {τ : AlmostHiggsField P} {τbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (ht : SmoothConjugateField P τbar) (hb : ConjugatePair K τ τbar)
    (hn : 0 < a₀) (hl : 0 < l) :
    let G := H.splitForm Ω η l
    let hG := H.hermitian_of_induces ind hΩ hη hl
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ G hG =
      F.exteriorDegree (realHiggs P τ) (shiftedHorizontal P R τ τbar ht)
        (verticalModel g) Ω ζ G hG := by
  have hG := H.hermitian_of_induces ind hΩ hη hl
  obtain ⟨L⟩ := PureLift.exists_orthogonalLift hη hG
  have he {α : AlmostHiggsField P} {β : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
      (hβ : SmoothConjugateField P β) (hα : ConjugatePair K α β) :
      F.exteriorDegree (realHiggs P α) (shiftedHorizontal P R α β hβ)
        (verticalModel g) Ω ζ (H.splitForm Ω η l) hG = L.horizontalDegree hG ζ := by
    refine L.exteriorDegree_eq_horizontal hη hG
      (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
      ?_ hΩ hζ (Z₀) (F.slice_of_induces_hol ind hΩ) (closed_slice ind hΩ (Z₀))
      (fun _ => fiberHamiltonian_of_inclusion hβ hk hα ind)
      (bundle_continuousData P R α β hβ (Graphs.continuousForm_of_smooth hΩ)) hn hl
    intro x b v
    rw [shifted_unshift]
    exact ind.orthogonal x b v
  exact (he hs hc).trans (he ht hb).symm

include hk hc hζ in
/-- Comparison with the global fiber integral. No comoment map is
required if the inducing form itself is given. -/
theorem split_degree_of_inclusion (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ (H.splitForm Ω η l)
      (H.hermitian_of_induces ind hΩ hη hl) =
      ((n₀+k₀-1).choose k₀ : ℝ) * l ^ (n₀-1) * F.canonicalDegree ind hΩ hη ζ := by
  let : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (P.smooth.comp F.smooth).continuous)
  have hG := H.hermitian_of_induces ind hΩ hη hl
  obtain ⟨L⟩ := PureLift.exists_orthogonalLift hη hG
  change _ = _ * intrinsicDegree hΩ hη (Z₀) ζ
  rw [← L.transgressedDegree_eq_intrinsic hΩ hη (Z₀)]
  refine L.combined_transgressed_degree hη hG
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    ?_ hΩ hζ (Z₀) (F.slice_of_induces_hol ind hΩ) (closed_slice ind hΩ (Z₀))
    (fun _ => fiberHamiltonian_of_inclusion hs hk hc ind)
    (bundle_continuousData P R θ θbar hs (Graphs.continuousForm_of_smooth hΩ)) hn hl
  intro x b v
  rw [shifted_unshift]
  exact ind.orthogonal x b v

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
