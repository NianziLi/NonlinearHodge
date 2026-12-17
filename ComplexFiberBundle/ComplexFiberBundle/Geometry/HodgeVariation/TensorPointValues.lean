import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {B E F Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

set_option maxHeartbeats 2400000

/-- Lie derivatives of the fiber complex structure and relative Higgs form,
with the sign convention of pullback by the flow of X. -/
def infinitesimalPair (J : B × E → E →L[ℝ] E) (Φ : B × E → E →L[ℝ] Z)
    (b : B) (x : E) (X : E → E) (u : E) : E × Z :=
  (-fderiv ℝ X x (J (b,x) u) +
      (fderiv ℝ J (b,x) (0,X x) u + J (b,x) (fderiv ℝ X x u)),
    fderiv ℝ Φ (b,x) (0,X x) u + Φ (b,x) (fderiv ℝ X x u))

variable {J : B × E → E →L[ℝ] E} {Φ : B × E → E →L[ℝ] Z}
    {b : B} {x : E} {v : B} {W : E → E}
    {z : B × E → F} {a : B × F → F →L[ℂ] Z}

/-- The derivative of the coordinate expression of X along u.
The second differential of z is symmetric. -/
private def pushedDerivative (z : B × E → F) (b : B) (x : E) (X : E → E) (u : E) :=
  ds z (b,x) (0,X x) u + slope z (b,x) (fderiv ℝ X x u)

private theorem pushedDerivative_complex (h : Adapted J Φ b x v W z a)
    (dj : DifferentiableAt ℝ J (b,x)) {X : E → E} (dx : DifferentiableAt ℝ X x) (u : E) :
    pushedDerivative z b x (fun y => J (b,y) (X y)) u =
      Complex.I • pushedDerivative z b x X u := by
  have hd := (dj.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) b x)).clm_apply
    dx.hasFDerivAt
  have he : fderiv ℝ (fun y => J (b,y) (X y)) x u =
      J (b,x) (fderiv ℝ X x u) + fderiv ℝ J (b,x) (0,u) (X x) :=
    DFunLike.congr_fun hd.fderiv u
  have hs (r t : E) : ds z (b,x) (0,r) t = ds z (b,x) (0,t) r :=
    symD h.1 (0,r) (0,t)
  have hj := (h.2.2.2.2.self_of_nhds (fderiv ℝ X x u)).1
  dsimp only [pushedDerivative]
  rw [he,map_add,hj,verticalJ h dj,hs u (X x),hs u (J (b,x) (X x)),smul_add]
  abel

private theorem pushed_pair_fst (h : Adapted J Φ b x v W z a)
    (dj : DifferentiableAt ℝ J (b,x)) (X : E → E) (u : E) :
    slope z (b,x) (infinitesimalPair J Φ b x X u).1 =
      Complex.I • pushedDerivative z b x X u - pushedDerivative z b x X (J (b,x) u) := by
  dsimp only [infinitesimalPair,pushedDerivative]
  rw [map_add,map_neg,map_add,verticalJ h dj,
    (h.2.2.2.2.self_of_nhds (fderiv ℝ X x u)).1,smul_add]
  abel

private theorem pushed_pair_snd (h : Adapted J Φ b x v W z a)
    (dp : DifferentiableAt ℝ Φ (b,x)) (X : E → E) (u : E) :
    (infinitesimalPair J Φ b x X u).2 =
      fderiv ℂ a (b,z (b,x)) (0,slope z (b,x) (X x)) (slope z (b,x) u) +
      a (b,z (b,x)) (pushedDerivative z b x X u) := by
  dsimp only [infinitesimalPair,pushedDerivative]
  rw [verticalPhi h dp,(h.2.2.2.2.self_of_nhds (fderiv ℝ X x u)).2,map_add,add_assoc]
  rfl

/-- In adapted coordinates the infinitesimal action is complex linear
in the vector field. Both Lie derivatives use the same field. -/
theorem infinitesimalPair_complex (h : Adapted J Φ b x v W z a)
    (dj : DifferentiableAt ℝ J (b,x)) (dp : DifferentiableAt ℝ Φ (b,x))
    {X : E → E} (dx : DifferentiableAt ℝ X x) (u : E) :
    infinitesimalPair J Φ b x (fun y => J (b,y) (X y)) u =
      (J (b,x) (infinitesimalPair J Φ b x X u).1,
        Complex.I • (infinitesimalPair J Φ b x X u).2) := by
  have hj (t : E) : slope z (b,x) (J (b,x) t) = Complex.I • slope z (b,x) t :=
    (h.2.2.2.2.self_of_nhds t).1
  apply Prod.ext
  · change (infinitesimalPair J Φ b x (fun y => J (b,y) (X y)) u).1 =
      J (b,x) (infinitesimalPair J Φ b x X u).1
    apply h.2.1
    rw [pushed_pair_fst h dj,hj,pushed_pair_fst h dj,
      pushedDerivative_complex h dj dx,pushedDerivative_complex h dj dx,smul_sub]
  · change (infinitesimalPair J Φ b x (fun y => J (b,y) (X y)) u).2 =
      Complex.I • (infinitesimalPair J Φ b x X u).2
    have he : ((0 : B),slope z (b,x) (J (b,x) (X x))) =
        Complex.I • ((0 : B),slope z (b,x) (X x)) :=
      Prod.ext (smul_zero Complex.I).symm (hj _)
    rw [pushed_pair_snd h dp,pushed_pair_snd h dp,pushedDerivative_complex h dj dx,
      he,map_smul,smul_apply,map_smul,smul_add]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P S E G ι : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {U : Set B}
    {K : ι → B × E → B →L[ℝ] E}
    {J : ι → B × E → E →L[ℝ] E} {Φ : ι → B × E → E →L[ℝ] Z}
    {b : B}


/-- All pointwise tangent values in the real charts. Values outside a
chart are omitted. No completion or topology is imposed on this space. -/
abbrev Values (A : Atlas P E S G ι) (Z : Type*) :=
  ∀ i, (A.c i).target → E → E × Z

def fields (A : Atlas P E S G ι) : Submodule ℝ (ι → E → E) where
  carrier := {X | Field A X}
  zero_mem' := by
    constructor
    · exact fun _ => contDiffOn_const
    · intros; exact map_zero _
    · intros; rfl
  add_mem' := by
    intro X Y h k
    change Field A X at h
    change Field A Y at k
    constructor
    · exact fun i => (h.smooth i).add (k.smooth i)
    · intro i j x hx hj
      simp only [Pi.add_apply,map_add,h.natural i j x hx hj,k.natural i j x hx hj]
    · intro i g x hx
      simp only [Pi.add_apply,h.inv i g x hx,k.inv i g x hx]
  smul_mem' := by
    intro c X h
    change Field A X at h
    constructor
    · exact fun i => contDiffOn_const.smul (h.smooth i)
    · intro i j x hx hj
      simp only [Pi.smul_apply,map_smul,h.natural i j x hx hj]
    · intro i g x hx
      simp only [Pi.smul_apply,h.inv i g x hx]

theorem fieldD (X : fields A) (i : ι) (x : (A.c i).target) :
    DifferentiableAt ℝ (X.val i) x.val :=
  (((show Field A X.val from X.property).smooth i).contDiffAt
    ((A.c i).open_target.mem_nhds x.property)).differentiableAt (by simp)

/-- Infinitesimal pullback by equivariant vector fields. -/
def orbitMap (A : Atlas P E S G ι) (J : ι → B × E → E →L[ℝ] E)
    (Φ : ι → B × E → E →L[ℝ] Z) (b : B) :
    fields A →ₗ[ℝ] Values A Z where
  toFun X i x u := infinitesimalPair (J i) (Φ i) b x.val (X.val i) u
  map_add' X Y := by
    funext i x u
    change infinitesimalPair (J i) (Φ i) b x.val (X.val i + Y.val i) u =
      infinitesimalPair (J i) (Φ i) b x.val (X.val i) u +
      infinitesimalPair (J i) (Φ i) b x.val (Y.val i) u
    have h : ((0 : B),X.val i x.val + Y.val i x.val) =
        ((0 : B),X.val i x.val) + ((0 : B),Y.val i x.val) := by simp
    simp only [infinitesimalPair,Pi.add_apply,fderiv_add (fieldD X i x) (fieldD Y i x),h,
      map_add,add_apply]
    apply Prod.ext <;> simp <;> abel
  map_smul' c X := by
    funext i x u
    change infinitesimalPair (J i) (Φ i) b x.val (c • X.val i) u =
      c • infinitesimalPair (J i) (Φ i) b x.val (X.val i) u
    have h : ((0 : B),c • X.val i x.val) = c • ((0 : B),X.val i x.val) := by simp
    simp only [infinitesimalPair,Pi.smul_apply,fderiv_const_smul (fieldD X i x) c,h,map_smul,
      smul_apply]
    apply Prod.ext <;> simp [smul_add]

/-- Pointwise complex structure on tangent values before quotienting. -/
def I (A : Atlas P E S G ι) (J : ι → B × E → E →L[ℝ] E) (b : B) :
    Values A Z →ₗ[ℝ] Values A Z where
  toFun w i x u := (J i (b,x.val) (w i x u).1,Complex.I • (w i x u).2)
  map_add' v w := by
    funext i x u
    simp [smul_add]
  map_smul' c w := by
    funext i x u
    simp [smul_comm Complex.I c]

/-- Actual parameter derivative at fixed bundle points. -/
def speed (A : Atlas P E S G ι) (J : ι → B × E → E →L[ℝ] E)
    (Φ : ι → B × E → E →L[ℝ] Z) (b : B) : B →ₗ[ℝ] Values A Z where
  toFun v i x u :=
    (fderiv ℝ (J i) (b,x.val) (v,0) u,fderiv ℝ (Φ i) (b,x.val) (v,0) u)
  map_add' v w := by
    funext i x u
    have e : (v+w,(0 : E)) = (v,(0 : E)) + (w,(0 : E)) := by simp
    simp only [e,map_add,add_apply]
    rfl
  map_smul' c v := by
    funext i x u
    have e : (c • v,(0 : E)) = c • (v,(0 : E)) := by simp
    simp only [e,map_smul,smul_apply]
    rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TensorJet
end
