import NonlinearBKNMorphism.Examples.ProjectiveAtlas

/-!
# Infinitesimal projective action of an endomorphism

The projective tangent vector at a line is represented by the curve
of lines through `w + t • M w`. Differentiating the equality of lines
determines the derivative in an arbitrary homogeneous lift modulo
the line. The same calculation applies to the adjoint.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {k : ℕ}
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × (Affine.Model k)) T] [IsManifold 𝓘(ℂ,B × (Affine.Model k)) 1 T]

namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor


open Subbundles Filter
open scoped LinearAlgebra.Projectivization InnerProductSpace Topology

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G]
    {K : S → Gauge B E} {j : S → G →ₗᵢ[ℂ] E}
    {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {F : ImmersedFamily (inducedJ P R) (B × Affine.Model k) T}
    {Ω : Subfibrations.TwoForm (B × V) X}

local notation "W₀" => Affine.Model k
local notation "D₀" => B × Affine.Model k
local notation "X₀" => B × V
local notation "π₀" => P.f ∘ F.u
local notation "J₀" => F.fiberInclusion

omit [FiniteDimensional ℂ E] in
/-- Derivatives of representatives of a common moving line agree
modulo the line, after rescaling by their ratio at the initial point. -/
theorem ray_velocity (M : E →L[ℂ] E) {p : ℝ → E} {v w : E}
    (hp : HasDerivAt p v 0) (hw : w ≠ 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (a : p t ≠ 0) (b : w + t • M w ≠ 0),
      Projectivization.mk ℂ (p t) a = Projectivization.mk ℂ (w + t • M w) b) :
    ∃ c : ℂ, v = M (p 0) - c • p 0 := by
  let q := fun t : ℝ => w + t • M w
  have hq : HasDerivAt q (M w) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (M w)).const_add w
  obtain ⟨hz,_,he⟩ := h.self_of_nhds
  let z := p 0
  have h0 : q 0 = w := by simp [q]
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he.symm
  have haw : a • z = w := ha.trans h0
  have hne : a ≠ 0 := fun e => hw (haw.symm.trans (by rw [e,zero_smul]))
  let L := (⟪z,z⟫_ℂ)⁻¹ • innerSL ℂ z
  let l := L.restrictScalars ℝ
  have hl : L z = 1 := inv_mul_cancel₀ (inner_self_ne_zero.mpr hz)
  have h' : (l ∘ q) • p =ᶠ[𝓝 (0 : ℝ)] (l ∘ p) • q := by
    filter_upwards [h] with t ht
    obtain ⟨_,_,ht⟩ := ht
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp ht
    change L (q t) • p t = L (p t) • q t
    change a • q t = p t at ha
    rw [← ha,map_smul,smul_comm,smul_eq_mul,smul_smul]
  have h₁ := (l.hasFDerivAt.comp_hasDerivAt 0 hq).smul hp
  have h₂ := (l.hasFDerivAt.comp_hasDerivAt 0 hp).smul hq
  have d := h₁.unique (h₂.congr_of_eventuallyEq h')
  change L (q 0) • v + L (M w) • z = L z • M w + L v • q 0 at d
  rw [h0,← haw,map_smul L,map_smul M,hl,smul_eq_mul,mul_one,one_smul] at d
  refine ⟨L (M (a • z)) / a - L v,?_⟩
  apply smul_right_injective E hne
  change a • v = a • (M z - _ • z)
  rw [smul_sub,smul_smul,mul_sub,mul_div_cancel₀ _ hne,sub_smul,← smul_smul a (L v),
    smul_comm a (L v)]
  rw [map_smul M]
  rw [eq_sub_iff_add_eq.mpr d]
  abel


/-- The tangent to the projective action of M, expressed without any
choice of homogeneous lift or local coordinates at the point. -/
def LineVelocity (q : X → ℙ ℂ E) (x : X) (M : E →L[ℂ] E) (v : B × V) : Prop :=
  ∃ (w : E) (_ : w ≠ 0) (p : ℝ → X), p 0 = x ∧
    MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B × V) p 0 ∧ D ℝ (B × V) p 0 1 = v ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ h : w + t • M w ≠ 0,
      q (p t) = Projectivization.mk ℂ (w + t • M w) h

namespace AmbientLines

variable (A : AmbientLines P K Ω)

omit [FiniteDimensional ℂ E] in
theorem tangent {s : S} {x : X} (hx : P.f x = s) {M : E →L[ℂ] E} {v : B × V}
    (h : LineVelocity (A.point s) x M v) :
    ∃ a : ℂ, D X₀ E (A.lift s x) x v = M (A.lift s x x) - a • A.lift s x x := by
  obtain ⟨w,hw,p,rfl,hp,hv,hq⟩ := h
  let r := A.lift s (p 0)
  have hr := (A.smooth s _ hx).mdifferentiableAt (by simp)
  have hd := mfderiv_comp 0 hr hp
  rw [mfderiv_eq_fderiv] at hd
  have ht : HasDerivAt (r ∘ p) (D X₀ E r (p 0) v) 0 := by
    have hf : DifferentiableAt ℝ (r ∘ p) 0 := mdifferentiableAt_iff_differentiableAt.mp
      (hr.comp 0 hp)
    have he : fderiv ℝ (r ∘ p) 0 1 = D X₀ E r (p 0) v :=
      (DFunLike.congr_fun hd 1).trans (congrArg (D X₀ E r (p 0)) hv)
    rw [← he]
    exact hf.hasFDerivAt.hasDerivAt
  apply ray_velocity M ht hw
  filter_upwards [hq,hp.continuousAt.eventually (A.reads s _ hx)] with t hq hr
  obtain ⟨h1,he1⟩ := hq
  obtain ⟨h2,he2⟩ := hr
  exact ⟨h2,h1,he2.symm.trans he1⟩

open GeometricData
local instance ambientComplete : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

variable {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

/-- The Higgs and conjugate fields act projectively by a matrix and
its Hermitian adjoint in the ambient unitary frames. -/
def Represents (M : S → B → E →L[ℂ] E) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) : Prop :=
  ∀ s x, P.f x = s → ∀ b,
    LineVelocity (A.point s) x (M s b) (realVertical P x (θ.field x b)).val ∧
    LineVelocity (A.point s) x (M s b).adjoint (realVertical P x (θbar x (baseBar b))).val

def endomorphisms {M : S → B → E →L[ℂ] E} (h : A.Represents M θ θbar) :
    EndomorphismAction K Ω θ θbar where
  point := A.point
  matrix := M
  charts s x hx := by
    refine ⟨A.lift s x,A.smooth s x hx,A.reads s x hx,?_,?_⟩
    · intro b
      obtain ⟨a,ha⟩ := A.tangent hx (h s x hx b).1
      obtain ⟨d,hd⟩ := A.tangent hx (h s x hx b).2
      exact ⟨a,d,ha,hd⟩
    · intro u v
      refine (A.curvature s x hx u.val v.val).trans ?_
      exact congrArg₂ _ (Prod.ext u.property rfl) (Prod.ext v.property rfl)

end AmbientLines


namespace SubbundleLines

open GeometricData

variable {A : AmbientLines P K Ω} (C : SubbundleLines F A j)
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (hs : SmoothConjugateField P θbar)
    (ind : Induces g R (fun x => bilinear (val Ω x))) (hΩ : SmoothTwo Ω)
    {η : Subfibrations.TwoForm B S} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [CompactSpace T] [T2Space T]

local notation "n₀" => Module.finrank ℂ B
local notation "A₁" s => induced (K s) (j s)
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

include C in
/-- Corollary 5.38 from the action on projective lines, with no
coordinate or measure data for the projectivized subbundle. -/
theorem split_adiabatic {M : S → B → E →L[ℂ] E} (h : A.Represents M θ θbar)
    (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω 0 (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) *
        Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
          (fun s => firstChern (A₁ s) 0) :=
  (C.atlas ind).split_adiabatic_of_endomorphism hs ind hΩ H hη (A.endomorphisms h) hn hl

end SubbundleLines

end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
