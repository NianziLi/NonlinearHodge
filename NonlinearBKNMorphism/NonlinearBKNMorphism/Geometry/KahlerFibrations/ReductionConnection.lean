import NonlinearBKNMorphism.Geometry.KahlerFibrations.ReductionSplitting
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ReductionSmoothForms

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}


open Axes

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [LieGroup 𝓘(ℝ,K) ∞ J]
  [IsManifold 𝓘(ℝ,D) ∞ R] [FiniteDimensional ℝ K] [FiniteDimensional ℝ D]

namespace WeakReduction
variable (i : WeakReduction π J K D R)

theorem build_unitary (hs : i.split) :
    ∃ (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle),
      A.horizontal = i.globalLift hs ∧ AK.horizontal = i.reducedLift hs ∧
      ∀ r u, A.form (i.inc r) (i.di r u) = i.dhom (AK.form r u) := by
  obtain ⟨L,hL⟩ := Axes.make (π := π) (i.globalLift hs)
    (i.transport_base hs) (i.transport_invariant hs)
  obtain ⟨M,hM⟩ := Axes.make (π := i.bundle) (i.reducedLift hs)
    (i.base_lift hs) (i.lift_invariant hs)
  have he (r : R) (b : S.model) : L.l (i.inc r) b = i.di r (M.l r b) := by
    rw [hL,hM]
    exact i.transport_inc hs r b
  have ha (r : R) (u : D) : L.a (i.inc r) (i.di r u) = i.dhom (M.a r u) := by
    apply orbit_injective π (i.inc r)
    rw [L.formula,← i.di_orbit,i.base_di,he]
    change _ = i.di r (Axes.orbit i.bundle r (M.a r u))
    rw [M.formula,map_sub]
  obtain ⟨A,AK,h₁,h₂,h₃,h₄⟩ := makeConnections i hs (i.split_tangent hs) L M ha
  exact ⟨A,AK,h₁.trans hL,h₂.trans hM,by rw [h₃,h₄]; exact ha⟩

/-- The actual intersection of the embedded tangent space with its
complex rotation, written as a complex linear subspace. -/
def space (r : R) : Submodule ℂ P.model where
  carrier := {u | i.inBoth r u}
  zero_mem' := ⟨⟨0,map_zero _⟩,0,by rw [map_zero,smul_zero]⟩
  add_mem' := by
    rintro u v ⟨⟨a,ha⟩,b,hb⟩ ⟨⟨c,hc⟩,d,hd⟩
    exact ⟨⟨a+c,by rw [map_add,ha,hc]⟩,b+d,by rw [map_add,hb,hd,smul_add]⟩
  smul_mem' := by
    rintro z u ⟨⟨a,ha⟩,b,hb⟩
    refine ⟨⟨z.re • a + z.im • b,?_⟩,z.re • b - z.im • a,?_⟩
    · rw [map_add,map_smul,map_smul,ha,hb,← Complex.coe_smul,← Complex.coe_smul,
        ← mul_smul,← add_smul,Complex.re_add_im]
    · rw [map_sub,map_smul,map_smul,ha,hb]
      conv_rhs => rw [← Complex.re_add_im z,add_smul,mul_smul,Complex.coe_smul,
          Complex.coe_smul,smul_add,smul_comm Complex.I z.re,smul_comm Complex.I z.im,
          smul_smul,Complex.I_mul_I,neg_one_smul,smul_neg]
      exact sub_eq_add_neg _ _

omit [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [LieGroup 𝓘(ℝ,K) ∞ J]
    [IsManifold 𝓘(ℝ,D) ∞ R] [FiniteDimensional ℝ K] [FiniteDimensional ℝ D] in
/-- The second range condition can equivalently be phrased as
membership in the image of the imaginary rotation. -/
theorem mem_space_iff (r : R) (u : P.model) :
    u ∈ i.space r ↔ (∃ v, i.di r v = u) ∧ ∃ w, Complex.I • i.di r w = u := by
  constructor
  · rintro ⟨hv,w,hw⟩
    exact ⟨hv,-w,by rw [map_neg,hw,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]⟩
  · rintro ⟨hv,w,hw⟩
    exact ⟨hv,-w,by rw [map_neg,← hw,smul_smul,Complex.I_mul_I,neg_one_smul]⟩

omit [IsManifold 𝓘(ℝ,D) ∞ R] [FiniteDimensional ℝ K] [FiniteDimensional ℝ D] in
theorem horizontal_iff (hs : i.split) (r : R) (u : P.model) :
    u ∈ i.space r ↔ i.globalLift hs (i.inc r) (base π (i.inc r) u) = u := by
  change i.inBoth r u ↔ i.transport hs _ _ = u
  rw [i.transport_inc]
  constructor
  · rintro ⟨⟨v,rfl⟩,hv⟩
    rw [i.base_di]
    exact congrArg (i.di r) (i.lift_unique hs (i.lift_horizontal hs _ _) hv (i.base_lift hs _ _))
  · intro he
    refine ⟨⟨_,he⟩,?_⟩
    exact (i.lift_horizontal hs r _).imp (fun v hv => hv.trans (congrArg (Complex.I • ·) he))

/-- At a point in the reduction the actual derivative of the bundle
projection restricts to a complex isomorphism on the intersection. -/
def projection (hs : i.split) (r : R) : i.space r ≃ₗ[ℂ] S.model where
  toFun := fun u => base π (i.inc r) u.val
  map_add' := fun x y => map_add (base π (i.inc r)) x.val y.val
  map_smul' := fun z x => map_smul (base π (i.inc r)) z x.val
  invFun := fun b => ⟨i.globalLift hs (i.inc r) b, by
    apply (i.horizontal_iff hs r _).mpr
    rw [show base π (i.inc r) (i.globalLift hs (i.inc r) b) = b from
      i.transport_base hs _ b]⟩
  left_inv := fun x => Subtype.ext ((i.horizontal_iff hs r x.val).mp x.property)
  right_inv := i.transport_base hs (i.inc r)

/-- A unitary principal connection pair whose horizontal spaces are
exactly the indicated intersections and their full right translates.
The quantifier over all representatives is important for descent. -/
def HasHorizontalConnection : Prop :=
  (∀ r, ∃ e : i.space r ≃ₗ[ℂ] S.model,
    ∀ u : i.space r, e u = tangentD ℂ P.model S.model π.proj (i.inc r) u.val) ∧
  ∃ (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle),
    (∀ r u, A.form (i.inc r) (i.di r u) = i.dhom (AK.form r u)) ∧
    (∀ r b, A.horizontal (i.inc r) b = i.di r (AK.horizontal r b)) ∧
    (∀ r u, A.form (i.inc r) u = 0 ↔ u ∈ i.space r) ∧
    ∀ (r : R) (g : H.carrier) (u : P.model), A.form (π.act (i.inc r,g)) u = 0 ↔
      ∃ v ∈ i.space r, right π g (i.inc r) v = u

theorem horizontalConnection (hs : i.split) : i.HasHorizontalConnection := by
  obtain ⟨A,AK,hL,hM,ha⟩ := i.build_unitary hs
  have ker (r : R) (u : P.model) : A.form (i.inc r) u = 0 ↔ u ∈ i.space r := by
    rw [i.horizontal_iff hs,← hL]
    constructor
    · intro hu
      have he := A.decompose (i.inc r) u
      rw [hu,map_zero,add_zero] at he
      exact he
    · intro hu
      exact (congrArg (A.form (i.inc r)) hu.symm).trans (A.kills _ _)
  refine ⟨fun r => ⟨i.projection hs r,fun _ => rfl⟩,A,AK,ha,?_,ker,?_⟩
  · rw [hL,hM]
    exact i.transport_inc hs
  · intro r g u
    constructor
    · intro hu
      let b := base π (π.act (i.inc r,g)) u
      refine ⟨A.horizontal (i.inc r) b,(ker _ _).mp (A.kills _ _),?_⟩
      have he := A.decompose (π.act (i.inc r,g)) u
      rw [hu,map_zero,add_zero] at he
      exact (A.invariant g _ b).trans he
    · rintro ⟨v,hv,rfl⟩
      exact (A.formEquivariant g _ _).trans (by rw [(ker r v).mpr hv,map_zero])

end WeakReduction

variable {C : CompactLieInclusion H.model K H.carrier J}

def fromAtlas (i : ReductionAtlas π C D R) : WeakReduction π J K D R :=
  ⟨C.hom,C.smooth,i.bundle,i.inc,i.smooth,i.immersion,i.over,i.intertwines⟩

/-- Specialization for the principal connection data of Lemma 4.26. -/
theorem existsUnitary (i : ReductionAtlas π C D R) :
    ∃ (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle), IsUnitary i A AK := by
  obtain ⟨A,AK,_,_,ha⟩ := (fromAtlas i).build_unitary C.realForm
  exact ⟨A,AK,ha⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
end
