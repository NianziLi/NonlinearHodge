import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalFormsTangent

/-! # Local equations for horizontal sections of principal connections -/

noncomputable section
set_option quotPrecheck false

open Set Filter Topology CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

universe u

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)
local notation "J(" M "," N ")" => (J(M).prod J(N))

variable {X B G : ComplexManifold.{u}} [Group G.carrier] (P : PrincipalGeometry X B G)

/-- A solution for the group coordinate of a horizontal section over a
neighborhood in a principal trivialization. -/
structure GroupCoordinateSolution (A : P.ConnectionCoefficients) (b : B.carrier) where
  domain : Set B.carrier
  open_domain : IsOpen domain
  center : b ∈ domain
  inside : domain ⊆ (P.chart b).baseSet
  value : B.carrier → G.carrier
  holomorphic (t) : t ∈ domain → MDifferentiableAt J(B) J(G) value t
  equation (t) : t ∈ domain → ∀ v : B.model,
    mfderiv J(B) J(G) value t v = rightTangent G (value t) (A.coefficient b t v)

/-- Integrating the group-coordinate equation gives a horizontal section
of the original tangent projection. -/
def GroupCoordinateSolution.horizontalSection {A : P.ConnectionCoefficients} {b : B.carrier}
    (sol : GroupCoordinateSolution P A b) : HorizontalSection P (ConnectionCoefficients.tangentLift P A) b := by
  let e := P.chart b
  let q (t : B.carrier) := (t, sol.value t)
  let σ := e.toOpenPartialHomeomorph.symm ∘ q
  have target (t : B.carrier) (ht : t ∈ sol.domain) : q t ∈ e.target :=
    e.mem_target.2 (sol.inside ht)
  have over (t : B.carrier) (ht : t ∈ sol.domain) : P.projection.toFun (σ t) = t :=
    e.proj_symm_apply (target t ht)
  have dq (t : B.carrier) (ht : t ∈ sol.domain) : MDifferentiableAt J(B) J(B,G) q t :=
    mdifferentiableAt_id.prodMk (sol.holomorphic t ht)
  have ds (t : B.carrier) (ht : t ∈ sol.domain) : MDifferentiableAt J(B) J(X) σ t :=
    (P.inverse b (q t) (target t ht)).comp t (dq t ht)
  refine ⟨sol.domain, sol.open_domain, sol.center, σ, over, ds, ?_⟩
  intro t ht v
  have hx : σ t ∈ e.source := e.map_target (target t ht)
  let de : e.toOpenPartialHomeomorph.MDifferentiable J(X) J(B,G) :=
    ⟨fun x hx' => (P.forward b x hx').mdifferentiableWithinAt,
      fun z hz => (P.inverse b z hz).mdifferentiableWithinAt⟩
  have comp : (e : X.carrier → B.carrier × G.carrier) ∘ σ =ᶠ[𝓝 t] q :=
    (show ∀ᶠ s in 𝓝 t, s ∈ sol.domain from sol.open_domain.mem_nhds ht).mono
      fun s hs => e.apply_symm_apply (target s hs)
  have md := comp.mfderiv_eq (I := J(B)) (I' := J(B,G))
  rw [mfderiv_comp t (P.forward b _ hx) (ds t ht)] at md
  apply (de.mfderiv hx).injective
  change ((mfderiv J(X) J(B,G) e (σ t)).comp (mfderiv J(B) J(X) σ t)) v =
    mfderiv J(X) J(B,G) e (σ t) ((ConnectionCoefficients.tangentLift P A (σ t)).val v)
  rw [md, ConnectionCoefficients.tangentLift_coordinates P A hx, over t ht,
    show (e (σ t)).2 = sol.value t from congrArg Prod.snd (e.apply_symm_apply (target t ht))]
  have hId : MDifferentiableAt J(B) J(B) (id : B.carrier → B.carrier) t := mdifferentiableAt_id
  have d := hId.mfderiv_prod (sol.holomorphic t ht)
  change mfderiv J(B) J(B,G) (fun s => (id s, sol.value s)) t v = _
  rw [d, mfderiv_id]
  exact congrArg (fun z : G.model => (v, z)) (sol.equation t ht v)

/-- One group-coordinate solution near each base point suffices to build
the complete principal bundle and its original right action. -/
def completePrincipalOfGroupSolutions (A : P.ConnectionCoefficients)
    (solutions : ∀ b, GroupCoordinateSolution P A b) :
    Σ Y : CompleteBundle B, Y.PrincipalRightAction (G := G.carrier) :=
  let invariant := ConnectionCoefficients.tangentLift_invariant P A
  let products := P.horizontalProductsOfSections
    (fun b => GroupCoordinateSolution.horizontalSection P (solutions b)) invariant
  ⟨products.toCompleteBundle P.projection.holomorphic, P.completeRightAction invariant products⟩

/-- The ordinary complex ODE in a base coordinate and a group
coordinate. The right-hand side is the vertical part of the original
horizontal graph, evaluated at the complex coordinate velocity `1`. -/
def complexEquation (A : P.ConnectionCoefficients) (b : B.carrier)
    (e : OpenPartialHomeomorph B.carrier ℂ) (d : OpenPartialHomeomorph G.carrier G.model)
    (z : ℂ) (w : G.model) : G.model :=
  mfderiv J(G) 𝓘(ℂ,G.model) d (d.symm w)
    (rightTangent G (d.symm w) (A.coefficient b (e.symm z)
      (mfderiv 𝓘(ℂ,ℂ) J(B) e.symm z (1 : ℂ))))

/-- A solution of the complex ODE on an open neighborhood in the scalar
base coordinate, in holomorphic coordinates on the base and the group. -/
structure ComplexCoordinateSolution (A : P.ConnectionCoefficients) (b : B.carrier) where
  baseChart : OpenPartialHomeomorph B.carrier ℂ
  groupChart : OpenPartialHomeomorph G.carrier G.model
  baseHolomorphic : baseChart.MDifferentiable J(B) 𝓘(ℂ,ℂ)
  groupHolomorphic : groupChart.MDifferentiable J(G) 𝓘(ℂ,G.model)
  base_center : b ∈ baseChart.source
  domain : Set ℂ
  open_domain : IsOpen domain
  center : baseChart b ∈ domain
  value : ℂ → G.model
  inside (z) : z ∈ domain → value z ∈ groupChart.target
  equation (z) : z ∈ domain → HasDerivAt value
    (P.complexEquation A b baseChart groupChart z (value z)) z

/-- Decoding the complex ODE gives the horizontal derivative for every
tangent vector, by complex linearity and the inverse chart derivative. -/
def ComplexCoordinateSolution.toGroupSolution {A : P.ConnectionCoefficients} {b : B.carrier}
    (s : ComplexCoordinateSolution P A b) : GroupCoordinateSolution P A b := by
  let e := s.baseChart
  let d := s.groupChart
  let dom := (e.source ∩ e ⁻¹' s.domain) ∩ (P.chart b).baseSet
  let value := d.symm ∘ s.value ∘ e
  have hDom : IsOpen dom :=
    (e.continuousOn_toFun.isOpen_inter_preimage e.open_source s.open_domain).inter
      (P.chart b).open_baseSet
  have hDiff (t : B.carrier) (ht : t ∈ dom) :
      MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,G.model) s.value (e t) :=
    (s.equation (e t) ht.1.2).differentiableAt.mdifferentiableAt
  have reg (t : B.carrier) (ht : t ∈ dom) : MDifferentiableAt J(B) J(G) value t :=
    (s.groupHolomorphic.mdifferentiableAt_symm (s.inside _ ht.1.2)).comp t
      ((hDiff t ht).comp t (s.baseHolomorphic.mdifferentiableAt ht.1.1))
  refine ⟨dom, hDom, ⟨⟨s.base_center,s.center⟩,P.covers b⟩, fun _ ht => ht.2, value, reg, ?_⟩
  intro t ht v
  have hv : value t ∈ d.source := d.map_target (s.inside _ ht.1.2)
  have germ : d ∘ value =ᶠ[𝓝 t] s.value ∘ e :=
    (show ∀ᶠ r in 𝓝 t, r ∈ dom from hDom.mem_nhds ht).mono
      fun r hr => d.right_inv (s.inside _ hr.1.2)
  have ge : e.symm ∘ e =ᶠ[𝓝 t] id :=
    (show ∀ᶠ r in 𝓝 t, r ∈ e.source from e.open_source.mem_nhds ht.1.1).mono
      fun r hr => e.left_inv hr
  let k : B.model →L[ℂ] ℂ := mfderiv J(B) 𝓘(ℂ,ℂ) e t
  let l : ℂ →L[ℂ] B.model := mfderiv 𝓘(ℂ,ℂ) J(B) e.symm (e t)
  have kinv : l.comp k = ContinuousLinearMap.id ℂ B.model := by
    have p := ge.mfderiv_eq (I := J(B)) (I' := J(B))
    rw [mfderiv_comp t (s.baseHolomorphic.mdifferentiableAt_symm (e.map_source ht.1.1))
      (s.baseHolomorphic.mdifferentiableAt ht.1.1), mfderiv_id] at p
    exact p
  have scale : (k v) • l 1 = v := by
    calc
      (k v) • l 1 = l (k v) := by
        simpa only [smul_eq_mul,mul_one] using (l.map_smul (k v) 1).symm
      _ = v := congrArg (fun L : B.model →L[ℂ] B.model => L v) kinv
  have de := germ.mfderiv_eq (I := J(B)) (I' := 𝓘(ℂ,G.model))
  rw [mfderiv_comp t (s.groupHolomorphic.mdifferentiableAt hv) (reg t ht),
    mfderiv_comp t (hDiff t ht) (s.baseHolomorphic.mdifferentiableAt ht.1.1),
    mfderiv_eq_fderiv, (s.equation (e t) ht.1.2).hasFDerivAt.fderiv] at de
  let F : G.model →L[ℂ] G.model := mfderiv J(G) 𝓘(ℂ,G.model) d (value t)
  apply (s.groupHolomorphic.mfderiv hv).injective
  change F (mfderiv J(B) J(G) value t v) =
    F (rightTangent G (value t) (A.coefficient b t v))
  have lhs := congrArg (fun M : B.model →L[ℂ] G.model => M v) de
  change F (mfderiv J(B) J(G) value t v) =
    (k v) • P.complexEquation A b e d (e t) (s.value (e t)) at lhs
  rw [lhs]
  change (k v) • F (rightTangent G (value t) (A.coefficient b (e.symm (e t)) (l 1))) =
    F (rightTangent G (value t) (A.coefficient b t v))
  rw [e.left_inv ht.1.1, ← F.map_smul, ← (rightTangent G (value t)).map_smul,
    ← (A.coefficient b t).map_smul, scale]

/-- Local complex ODE solutions give the complete geometric principal
bundle and the right action used in its monodromy. -/
def completePrincipalOfComplexSolutions (A : P.ConnectionCoefficients)
    (solutions : ∀ b, ComplexCoordinateSolution P A b) :
    Σ Y : CompleteBundle B, Y.PrincipalRightAction (G := G.carrier) :=
  P.completePrincipalOfGroupSolutions A (fun b => ComplexCoordinateSolution.toGroupSolution P (solutions b))

end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
