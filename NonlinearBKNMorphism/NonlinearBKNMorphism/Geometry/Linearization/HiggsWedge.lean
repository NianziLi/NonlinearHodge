import NonlinearBKNMorphism.Geometry.Linearization.IntrinsicHiggsJet

/-!
# Global linearization and the (2,0) pseudo-curvature

The endomorphism is complex linear in its base argument. Its wedge
with the original tensor has a connection-independent interpretation
by the scalar bracket. The mixed pseudo-curvature formula remains
valid after any tensorial perturbation of the connection.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

local instance wedgeFinite : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V

namespace ProductChart

variable (C : ProductChart P W)

theorem higgs_linear (θ : AlmostHiggsField P) {y : B × W} (hy : y ∈ C.c.target)
    (a b : B) (r : ℂ) :
    C.higgsLocal θ (a+b) y = C.higgsLocal θ a y + C.higgsLocal θ b y ∧
    C.higgsLocal θ (r • b) y = r • C.higgsLocal θ b y := by
  let x := C.c.symm y
  have hx : x ∈ C.c.source := C.c.map_target hy
  have hs := (C.over x hx).1
  let T := C.baseFrame hs
  have e (v : B) : C.higgsLocal θ v y = C.frame hx (θ.field x (T.symm v)) := by
    have h := C.components_frame (C.contracted θ v) hx
    have hc : C.c x = y := C.c.right_inv hy
    have h' := C.argument_center hs (T.symm v)
    rw [show C.baseFrame hs (T.symm v) = v from T.apply_symm_apply v] at h'
    rw [hc,contracted,h'] at h
    exact h
  rw [e,e,e,e]
  simp

theorem higgs_jet_linear (hθ : RelativeField θ) (hx : x ∈ C.c.source)
    (a b : B) (r : ℂ) :
    verticalD (C.higgsLocal θ (a+b)) (C.c x) =
      verticalD (C.higgsLocal θ a) (C.c x) + verticalD (C.higgsLocal θ b) (C.c x) ∧
    verticalD (C.higgsLocal θ (r • b)) (C.c x) =
      r • verticalD (C.higgsLocal θ b) (C.c x) := by
  let G (a : B) := fun z => C.higgsLocal θ a ((C.c x).1,z)
  have d (a : B) : DifferentiableAt ℂ (G a) (C.c x).2 := (C.higgs_relative hθ hx a).fiber
  have h : ∀ᶠ z in 𝓝 (C.c x).2, G (a+b) z = G a z + G b z ∧ G (r • b) z = r • G b z := by
    have ht : ContinuousAt (fun z : W => ((C.c x).1,z)) (C.c x).2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht.eventually (C.c.open_target.mem_nhds (C.c.map_source hx))] with z hz
    exact C.higgs_linear θ hz a b r
  exact ⟨((d a).hasFDerivAt.fun_add (d b).hasFDerivAt |>.congr_of_eventuallyEq
    (h.mono fun _ he => he.1)).fderiv, ((d b).hasFDerivAt.const_smul r |>.congr_of_eventuallyEq
    (h.mono fun _ he => he.2)).fderiv⟩

end ProductChart

namespace FiberConnection

variable (N : FiberConnection P)

theorem higgsJet_linear (hθ : RelativeField θ) (x : X) (a b : B) (r : ℂ) :
    N.higgsJet θ x (a+b) = N.higgsJet θ x a + N.higgsJet θ x b ∧
    N.higgsJet θ x (r • b) = r • N.higgsJet θ x b := by
  obtain ⟨C,hx⟩ := product_at P x
  let E := C.baseFrame (C.over _ hx).1
  have f (a : B) (v : P.T10 x) :
      C.frame hx (N.higgsJet θ x a v) =
        verticalD (C.higgsLocal θ (E a)) (C.c x) (C.frame hx v) +
          N.symbol C (C.c x) (C.frame hx v) (C.higgsLocal θ (E a) (C.c x)) := by
    have h := N.jet_frame hθ C hx (E a) v
    rw [show C.argument (E a) (P.f x) = a from C.argument_center _ a] at h
    exact h
  obtain ⟨he,hr⟩ := C.higgs_linear θ (C.c.map_source hx) (E a) (E b) r
  obtain ⟨hde,hdr⟩ := C.higgs_jet_linear hθ hx (E a) (E b) r
  constructor
  · apply LinearMap.ext
    intro v
    apply (C.frame hx).injective
    rw [LinearMap.add_apply,map_add,f,f,f,map_add,he,hde,add_apply,map_add]
    abel
  · apply LinearMap.ext
    intro v
    apply (C.frame hx).injective
    rw [LinearMap.smul_apply,map_smul,f,f,map_smul,hr,hdr,smul_apply,
      map_smul,smul_add]

/-- Definition 2.23 as an End-valued (1,0) tensor. -/
def linearized (hθ : RelativeField θ) (x : X) : B →ₗ[ℂ] Module.End ℂ (P.T10 x) where
  toFun := N.higgsJet θ x
  map_add' a b := (N.higgsJet_linear hθ x a b 1).1
  map_smul' r b := (N.higgsJet_linear hθ x 0 b r).2

def wedge (hθ : RelativeField θ) (x : X) (a b : B) : P.T10 x :=
  N.linearized hθ x a (θ.field x b) - N.linearized hθ x b (θ.field x a)

/-- The scalar characterization on arbitrary smooth test functions.
The order of the vector fields is opposite the wedge order. -/
theorem wedge_bracket (hθ : RelativeField θ) (C : ProductChart P W)
    [FiniteDimensional ℂ W] (hx : x ∈ C.c.source) (a b : B)
    (g : X → ℂ) (hg : ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g x) :
    tangentAction B V x (N.wedge hθ x (C.argument a (P.f x)) (C.argument b (P.f x))).val g =
      tangentAction B V x (C.contracted θ b x).val
        (fieldAction B V (fun y => (C.contracted θ a y).val) g) -
      tangentAction B V x (C.contracted θ a x).val
        (fieldAction B V (fun y => (C.contracted θ b y).val) g) := by
  have d (v : B) : N.linearized hθ x (C.argument v (P.f x)) = N.cov x (C.contracted θ v) :=
    N.jet_eq θ C hx v
  rw [wedge,d,d]
  exact N.torsion x _ _ (θ.smooth _ _ (C.argument_smooth hx b))
    (θ.smooth _ _ (C.argument_smooth hx a)) g hg

theorem wedge_section (hθ : RelativeField θ) (C : ProductChart P W)
    [FiniteDimensional ℂ W] (hs : s ∈ C.domain u) (a b : B) :
    C.frame (x := u.map s) hs (N.wedge hθ (u.map s) (C.argument a s) (C.argument b s)) =
      -fieldBracket (fun z => C.higgsLocal θ a (C.d s,z))
        (fun z => C.higgsLocal θ b (C.d s,z)) (C.localGraph u (C.d s)) := by
  have h (v w : W) : N.symbol C (C.point u s) v w = N.symbol C (C.point u s) w v := by
    rw [C.point_eq hs,N.symbol_eq C hs,N.symbol_eq C hs,N.symmetric C hs]
  have e (a b : B) :
      C.frame (x := u.map s) hs (N.linearized hθ (u.map s) (C.argument a s)
        (θ.field (u.map s) (C.argument b s))) =
      linearHiggs (N.symbol C) (C.higgsLocal θ a) (C.localGraph u) (C.d s)
        (C.higgsLocal θ b (C.point u s)) := by
    rw [C.restriction θ hs]
    exact N.jet_section hθ C hs _ _
  rw [wedge,map_sub,e,e]
  exact pseudoCurvature20 (x := C.d s) (u := C.localGraph u) h _ _

/-- The linearized field is independent of the choice of connection
at every zero of the original contraction. -/
theorem independent (N' : FiberConnection P) (hθ : RelativeField θ) (x : X)
    (a : B) (hz : θ.field x a = 0) :
    N.linearized hθ x a = N'.linearized hθ x a := by
  obtain ⟨C,hx⟩ := product_at P x
  let b := C.baseFrame (C.over x hx).1 a
  have hb : C.argument b (P.f x) = a := C.argument_center _ _
  have h₀ : C.higgsLocal θ b (C.c x) = 0 := by
    rw [ProductChart.higgsLocal,C.components_frame _ hx,ProductChart.contracted,hb,hz,map_zero]
  apply LinearMap.ext
  intro v
  apply (C.frame hx).injective
  change C.frame hx (N.higgsJet θ x a v) = C.frame hx (N'.higgsJet θ x a v)
  rw [← hb,N.jet_frame hθ C hx,N'.jet_frame hθ C hx,h₀,map_zero,map_zero]

/-- An arbitrary change of the fiber (1,0) connection, including a
skew change. No condition is imposed on the antisymmetric part. -/
abbrev ChangeTensor (P : ComplexFiberBundleOver B V X S Y) :=
  ∀ x, P.T10 x →ₗ[ℂ] Module.End ℂ (P.T10 x)

def shiftedJet (hθ : RelativeField θ) (K : ChangeTensor P) (x : X) (a : B) :
    Module.End ℂ (P.T10 x) :=
  N.linearized hθ x a + (K x).flip (θ.field x a)

theorem shiftedJet_apply (hθ : RelativeField θ) (K : ChangeTensor P)
    (x : X) (a : B) (v : P.T10 x) :
    N.shiftedJet hθ K x a v = N.linearized hθ x a v + K x v (θ.field x a) := rfl

/-- Proposition 2.26 for the actual pullback frame. The second summand
in the pullback derivative and the correction in the linearization are
the same tensor evaluated on the section. -/
theorem mixed_shift (D : QuotientDbar P) (hθ : RelativeField θ) (C : ProductChart P W)
    [FiniteDimensional ℂ W] (hs : s ∈ C.domain u) (K : ChangeTensor P) (a b : B) :
    let f := C.localGraph u
    let Γ := dbarCoefficient P D C.d.symm C.g C.c.symm b
    let T := C.higgsLocal θ a
    let ξ := Sections.dbar P u D s (baseBar (C.argument b s))
    let v := C.argument a s
    let e := C.frame (x := u.map s) hs
    (-(pullbackD false (N.symbol C) Γ f b (fun t => T (t,f t)) (C.d s) +
      e (K (u.map s) ξ (higgsRestriction P u θ s v)))) +
      e (N.shiftedJet hθ K (u.map s) v ξ) = mixedPseudo Γ T (C.point u s) b := by
  dsimp only
  rw [shiftedJet_apply,map_add]
  have he := N.jet_section hθ C hs a (Sections.dbar P u D s (baseBar (C.argument b s)))
  change C.frame (x := u.map s) hs (N.linearized hθ (u.map s) (C.argument a s) _) = _ at he
  rw [he,← C.mixed_section D hθ hs (N.symbol C)]
  unfold higgsRestriction
  abel

end FiberConnection
end NonlinearBKNMorphism.Linearization.Curved
