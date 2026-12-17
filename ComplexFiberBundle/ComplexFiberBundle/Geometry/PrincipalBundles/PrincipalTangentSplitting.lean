import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalChartDifferential

/-! # Principal connection coefficients and the native tangent splitting -/

noncomputable section
set_option quotPrecheck false

open Set Filter Topology CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

universe u

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)
local notation "J(" M "," N ")" => (J(M).prod J(N))

variable {X B G : ComplexManifold.{u}} [Group G.carrier] (P : PrincipalGeometry X B G)

local notation "f" => P.projection.toFun

private theorem chart_right {i : B.carrier} {x : X.carrier} (hx : x ∈ (P.chart i).source)
    (g : G.carrier) :
    (P.chart i) ((P.right g).toFun x) = ((P.chart i x).1, (P.chart i x).2 * g) := by
  have h : (P.right g).toFun x ∈ (P.chart i).source :=
    (P.chart i).mem_source.2 ((P.right_over g x).symm ▸ (P.chart i).mem_source.1 hx)
  exact Prod.ext (((P.chart i).proj_toFun _ h).trans
    ((P.right_over g x).trans ((P.chart i).proj_toFun _ hx).symm)) (P.right_label _ _ hx _)

/-- The actual change of frames is the new fiber coordinate of the old local unit section. -/
def frameTransition (i j b : B.carrier) : G.carrier :=
  (P.chart j ((P.chart i).toOpenPartialHomeomorph.symm (b, 1))).2

/-- The transition between two actual principal charts is left
multiplication by the frame transition. -/
theorem chart_transition {i j : B.carrier} {x : X.carrier}
    (hi : x ∈ (P.chart i).source) (hj : x ∈ (P.chart j).source) :
    (P.chart j) x = changeFrame (P.frameTransition i j) ((P.chart i) x) := by
  let b := f x
  let g := (P.chart i x).2
  let x₀ := (P.chart i).toOpenPartialHomeomorph.symm (b, (1 : G.carrier))
  have hbi : b ∈ (P.chart i).baseSet := (P.chart i).mem_source.1 hi
  have hbj : b ∈ (P.chart j).baseSet := (P.chart j).mem_source.1 hj
  have hx₀ : f x₀ = b := (P.chart i).proj_symm_apply' hbi
  have h₀i : x₀ ∈ (P.chart i).source := (P.chart i).mem_source.2 (hx₀.symm ▸ hbi)
  have h₀j : x₀ ∈ (P.chart j).source := (P.chart j).mem_source.2 (hx₀.symm ▸ hbj)
  have c₀ : (P.chart i) x₀ = (b, (1 : G.carrier)) := (P.chart i).apply_symm_apply' hbi
  have right_value : (P.right g).toFun x₀ = x := by
    have h : (P.right g).toFun x₀ ∈ (P.chart i).source :=
      (P.chart i).mem_source.2 (((P.right_over g x₀).trans hx₀).symm ▸ hbi)
    apply (P.chart i).toOpenPartialHomeomorph.injOn h hi
    change (P.chart i) ((P.right g).toFun x₀) = (P.chart i) x
    rw [P.chart_right h₀i, c₀, one_mul]
    have eq : P.chart i x = (b, g) := Prod.ext (show (P.chart i x).1 = b from
      (P.chart i).proj_toFun _ hi) rfl
    exact eq.symm
  apply Prod.ext
  · exact ((P.chart j).proj_toFun _ hj).trans ((P.chart i).proj_toFun _ hi).symm
  · have h := P.right_label j x₀ h₀j g
    rw [right_value] at h
    change (P.chart j x).2 = P.frameTransition i j (P.chart i x).1 * g
    have hb : (P.chart i x).1 = f x := (P.chart i).proj_toFun _ hi
    rw [hb]
    exact h

/-- The transition is holomorphic on the overlap, directly from the
two ordinary principal trivializations. -/
theorem frameTransition_holomorphic {i j b : B.carrier}
    (hi : b ∈ (P.chart i).baseSet) (hj : b ∈ (P.chart j).baseSet) :
    MDifferentiableAt J(B) J(G) (P.frameTransition i j) b := by
  let q : B.carrier × G.carrier := (b, 1)
  let z := (P.chart i).toOpenPartialHomeomorph.symm q
  have hz : z ∈ (P.chart j).source :=
    (P.chart j).mem_source.2 (((P.chart i).proj_symm_apply' hi).symm ▸ hj)
  have hinv := (P.inverse i q ((P.chart i).mem_target.2 hi)).comp b
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  exact mdifferentiableAt_snd.comp b ((P.forward j z hz).comp b hinv)

private def differentiableChart (i : B.carrier) :
    (P.chart i).toOpenPartialHomeomorph.MDifferentiable J(X) J(B,G) :=
  ⟨fun x hx => (P.forward i x hx).mdifferentiableWithinAt,
    fun q hq => (P.inverse i q hq).mdifferentiableWithinAt⟩

private def localLift (i : B.carrier) (x : X.carrier) (hx : x ∈ (P.chart i).source)
    (A : B.model →L[ℂ] G.model) : B.model →L[ℂ] X.model :=
  (((P.differentiableChart i).mfderiv hx).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.id ℂ B.model).prod ((rightTangent G (P.chart i x).2).comp A))

private theorem localLift_coordinates {i : B.carrier} {x : X.carrier} (hx : x ∈ (P.chart i).source)
    (A : B.model →L[ℂ] G.model) (v : B.model) :
    mfderiv J(X) J(B,G) (P.chart i) x (P.localLift i x hx A v) =
      (v, rightTangent G (P.chart i x).2 (A v)) :=
  ((P.differentiableChart i).mfderiv hx).apply_symm_apply _

private theorem differential_proj_from_chart {i : B.carrier} {x : X.carrier}
    (hx : x ∈ (P.chart i).source) (w : X.model) :
    (mfderiv J(X) J(B,G) (P.chart i) x w).1 = mfderiv J(X) J(B) f x w := by
  have germ := (P.chart i).coe_fst_eventuallyEq_proj hx
  have m := germ.mfderiv_eq (I := J(X)) (I' := J(B))
  rw [mfderiv_comp x (I' := J(B,G)) mdifferentiableAt_fst (P.forward i x hx), mfderiv_fst] at m
  exact congrArg (fun L : X.model →L[ℂ] B.model => L w) m

/-- Intrinsic local coefficients at each base point, compatible by the
adjoint and right logarithmic derivative of the actual chart transitions. -/
structure ConnectionCoefficients where
  coefficient : B.carrier → B.carrier → B.model →L[ℂ] G.model
  overlap : ∀ (i j b : B.carrier), b ∈ (P.chart i).baseSet → b ∈ (P.chart j).baseSet →
    ∀ v : B.model, coefficient j b v =
      adjointTangent G (P.frameTransition i j b) (coefficient i b v) +
        rightLogDerivative G (P.frameTransition i j) b v

variable (A : P.ConnectionCoefficients)

private theorem localLift_agree {i j : B.carrier} {x : X.carrier}
    (hi : x ∈ (P.chart i).source) (hj : x ∈ (P.chart j).source) (v : B.model) :
    P.localLift i x hi (A.coefficient i (f x)) v = P.localLift j x hj (A.coefficient j (f x)) v := by
  let t := P.frameTransition i j
  let g := (P.chart i x).2
  have hbi := (P.chart i).mem_source.1 hi
  have hbj := (P.chart j).mem_source.1 hj
  have eq : (P.chart i) x = (f x, g) := Prod.ext ((P.chart i).proj_toFun _ hi) rfl
  have fiber : (P.chart j x).2 = t (f x) * g := by
    simpa only [changeFrame, eq] using congrArg Prod.snd (P.chart_transition hi hj)
  have germ : (P.chart j : X.carrier → B.carrier × G.carrier) =ᶠ[𝓝 x]
      changeFrame t ∘ (P.chart i) := by
    filter_upwards [(P.chart i).open_source.mem_nhds hi, (P.chart j).open_source.mem_nhds hj] with y hiy hjy
    exact P.chart_transition hiy hjy
  have ht : MDifferentiableAt J(B) J(G) t ((P.chart i) x).1 := by
    rw [eq]
    exact P.frameTransition_holomorphic hbi hbj
  apply ((P.differentiableChart j).mfderiv hj).injective
  change mfderiv J(X) J(B,G) (P.chart j) x (P.localLift i x hi (A.coefficient i (f x)) v) =
    mfderiv J(X) J(B,G) (P.chart j) x (P.localLift j x hj (A.coefficient j (f x)) v)
  rw [P.localLift_coordinates hj, germ.mfderiv_eq,
    mfderiv_comp x (P.changeFrame_holomorphic ht) (P.forward i x hi)]
  change mfderiv J(B,G) J(B,G) (changeFrame t) ((P.chart i) x)
      (mfderiv J(X) J(B,G) (P.chart i) x (P.localLift i x hi (A.coefficient i (f x)) v)) = _
  rw [P.localLift_coordinates hi]
  let dt (q : B.carrier × G.carrier) : (B.model × G.model) →L[ℂ] (B.model × G.model) :=
    mfderiv J(B,G) J(B,G) (changeFrame t) q
  change dt ((P.chart i) x) (v, rightTangent G g (A.coefficient i (f x) v)) =
    (v, rightTangent G (P.chart j x).2 (A.coefficient j (f x) v))
  rw [eq, fiber, A.overlap i j (f x) hbi hbj v]
  exact P.changeFrame_tangent (P.frameTransition_holomorphic hbi hbj) g v _

/-- The right-translated horizontal graphs glue to a splitting of the
native tangent projection on the original total space. -/
def ConnectionCoefficients.tangentLift (x : X.carrier) :
    TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x := by
  let i := f x
  have hi : x ∈ (P.chart i).source := (P.chart i).mem_source.2 (P.covers i)
  refine ⟨(P.localLift i x hi (A.coefficient i (f x))).toLinearMap, ?_⟩
  intro v
  change mfderiv J(X) J(B) f x (P.localLift i x hi (A.coefficient i (f x)) v) = v
  erw [← P.differential_proj_from_chart hi, P.localLift_coordinates hi]

/-- The constructed splitting has precisely the specified graph in
every principal trivialization. -/
theorem ConnectionCoefficients.tangentLift_coordinates {i : B.carrier} {x : X.carrier}
    (hi : x ∈ (P.chart i).source) (v : B.model) :
    mfderiv J(X) J(B,G) (P.chart i) x ((ConnectionCoefficients.tangentLift P A x).val v) =
      (v, rightTangent G (P.chart i x).2 (A.coefficient i (f x) v)) := by
  have hx : x ∈ (P.chart (f x)).source := (P.chart (f x)).mem_source.2 (P.covers (f x))
  change mfderiv J(X) J(B,G) (P.chart i) x
    (P.localLift (f x) x hx (A.coefficient (f x) (f x)) v) = _
  rw [P.localLift_agree A hx hi v, P.localLift_coordinates hi]

/-- The local graphs determine the global splitting uniquely. -/
theorem ConnectionCoefficients.tangentLift_unique
    (s : ∀ x : X.carrier, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)
    (coordinates : ∀ (i : B.carrier) (x : X.carrier), x ∈ (P.chart i).source → ∀ v : B.model,
      mfderiv J(X) J(B,G) (P.chart i) x ((s x).val v) =
        (v, rightTangent G (P.chart i x).2 (A.coefficient i (f x) v))) :
    s = ConnectionCoefficients.tangentLift P A := by
  funext x
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  let i := f x
  have hi : x ∈ (P.chart i).source := (P.chart i).mem_source.2 (P.covers i)
  apply ((P.differentiableChart i).mfderiv hi).injective
  exact (coordinates i x hi v).trans (ConnectionCoefficients.tangentLift_coordinates P A hi v).symm

private def translateFiber (g : G.carrier) (q : B.carrier × G.carrier) : B.carrier × G.carrier :=
  (q.1, q.2 * g)

include P in
private theorem translateFiber_holomorphic (g : G.carrier) (q : B.carrier × G.carrier) :
    MDifferentiableAt J(B,G) J(B,G) (translateFiber g) q :=
  mdifferentiableAt_fst.prodMk ((P.rightMultiplication_holomorphic g q.2).comp q mdifferentiableAt_snd)

include P in
private theorem translateFiber_tangent (g : G.carrier) (q : B.carrier × G.carrier)
    (v : B.model) (w : G.model) :
    mfderiv J(B,G) J(B,G) (translateFiber g) q (v, rightTangent G q.2 w) =
      (v, rightTangent G (q.2 * g) w) := by
  let R := fun y : G.carrier => y * g
  have h₁ : MDifferentiableAt J(B,G) J(B) (Prod.fst : B.carrier × G.carrier → B.carrier) q :=
    mdifferentiableAt_fst
  have h₂ : MDifferentiableAt J(B,G) J(G) (Prod.snd : B.carrier × G.carrier → G.carrier) q :=
    mdifferentiableAt_snd
  have hR : MDifferentiableAt J(G) J(G) R q.2 := P.rightMultiplication_holomorphic g q.2
  change mfderiv J(B,G) J(B,G)
    (fun p : B.carrier × G.carrier => (p.1, (R ∘ Prod.snd) p)) q (v, rightTangent G q.2 w) = _
  rw [h₁.mfderiv_prod (hR.comp q h₂), mfderiv_fst, mfderiv_comp q hR h₂, mfderiv_snd]
  change (v, mfderiv J(G) J(G) R q.2 (rightTangent G q.2 w)) = _
  exact congrArg (fun z : G.model => (v, z)) (P.rightTangent_right q.2 g w)

/-- The native splitting is right invariant because its local graphs use
right translation of the tangent vectors at the identity. -/
theorem ConnectionCoefficients.tangentLift_invariant :
    P.Invariant (ConnectionCoefficients.tangentLift P A) := by
  intro g x v
  let i := f x
  let y := (P.right g).toFun x
  have hx : x ∈ (P.chart i).source := (P.chart i).mem_source.2 (P.covers i)
  have hy : y ∈ (P.chart i).source :=
    (P.chart i).mem_source.2 ((P.right_over g x).symm ▸ P.covers i)
  have germ : (P.chart i : X.carrier → B.carrier × G.carrier) ∘ (P.right g).toFun =ᶠ[𝓝 x]
      translateFiber g ∘ (P.chart i : X.carrier → B.carrier × G.carrier) := by
    filter_upwards [(P.chart i).open_source.mem_nhds hx] with z hz
    exact P.chart_right hz g
  apply ((P.differentiableChart i).mfderiv hy).injective
  change ((mfderiv J(X) J(B,G) (P.chart i) y).comp (mfderiv J(X) J(X) (P.right g).toFun x))
    ((ConnectionCoefficients.tangentLift P A x).val v) =
      mfderiv J(X) J(B,G) (P.chart i) y ((ConnectionCoefficients.tangentLift P A y).val v)
  rw [← mfderiv_comp x (P.forward i y hy) ((P.right g).holomorphic x), germ.mfderiv_eq,
    mfderiv_comp x (P.translateFiber_holomorphic g _) (P.forward i x hx)]
  change mfderiv J(B,G) J(B,G) (translateFiber g) (P.chart i x)
    (mfderiv J(X) J(B,G) (P.chart i) x ((ConnectionCoefficients.tangentLift P A x).val v)) = _
  erw [ConnectionCoefficients.tangentLift_coordinates P A hx,
    ConnectionCoefficients.tangentLift_coordinates P A hy,
    show (P.chart i y).2 = (P.chart i x).2 * g from congrArg Prod.snd (P.chart_right hx g),
    show f y = f x from P.right_over g x]
  exact P.translateFiber_tangent g (P.chart i x) v _

end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
