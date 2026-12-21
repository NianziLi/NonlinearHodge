import NonlinearBKNMorphism.Algebra.LieAlgebras.SemisimpleCompactRealForm
import NonlinearBKNMorphism.Geometry.HiggsBundles.AssociatedHiggsProductFrames
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
Associated bundles, Definition 2.34, around line 1051. Auxiliary step for `CompactFormProductRetraction`.

We realize the complex automorphism group in the endomorphism space with
its subspace topology. Holomorphy and differentials are expressed after
inclusion into this space. Each covering neighborhood has disjoint open
sheets whose inverse maps have holomorphic extensions near the base point.

`SemisimpleCompactRealForm` gives nondegeneracy of the Killing form. The trace pairing gives
innerness and uniqueness for derivations. Differentiating the bracket
equations and applying the inverse function theorem gives local coordinates
on the automorphism group. Adjoint curves realize every inner derivation.
Connectedness gives surjectivity and centrality of the discrete kernel.
-/

noncomputable section

open Set Filter LieAlgebra
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open scoped Manifold Topology ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.Algebra.SemisimpleAdjointCovering

universe u

section Killing

variable (L : Type*) [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [LieAlgebra.IsSemisimple ℂ L]

private theorem killing_radical {z : L}
    (hz : ∀ y, killingForm ℂ L z y = 0) : z = 0 := by
  obtain ⟨U, decomp, _, realPair, negative⟩ :=
    NzLean.Algebra.SemisimpleCompactRealForm.existsCompactRealForm L
  obtain ⟨a, ha, b, hb, rfl⟩ := decomp z
  have eq (y : L) : killingForm ℂ L a y + Complex.I * killingForm ℂ L b y = 0 := by
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] using hz y
  have ea : a = 0 := by
    by_contra h
    apply ne_of_lt (negative a ha h)
    simpa [Complex.mul_re, realPair b hb a ha] using congrArg Complex.re (eq a)
  have eb : b = 0 := by
    by_contra h
    apply ne_of_lt (negative b hb h)
    simpa [Complex.mul_im, realPair a ha b hb] using congrArg Complex.im (eq b)
  simp [ea, eb]

/-- The Killing form identifies every derivation with a unique inner derivation. -/
private theorem inner_unique (D : Module.End ℂ L)
    (hD : ∀ x y, D ⁅x,y⁆ = ⁅D x,y⁆ + ⁅x,D y⁆) :
    ∃! w : L, ∀ x, ⁅w,x⁆ = D x := by
  let K := killingForm ℂ L
  have hK : Function.Injective K := by
    intro x y h
    apply sub_eq_zero.mp
    apply killing_radical L
    intro z
    change K (x - y) z = 0
    simp only [map_sub, h, sub_self, LinearMap.zero_apply]
  have onto : Function.Surjective K := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hK
    exact (Module.finBasis ℂ L).toDualEquiv.finrank_eq
  let t : L →ₗ[ℂ] ℂ := {
    toFun := fun x => LinearMap.trace ℂ L (D * LieAlgebra.ad ℂ L x)
    map_add' := by
      intro x y
      rw [map_add, mul_add, map_add]
    map_smul' := by
      intro c x
      simp only [map_smul, mul_smul_comm, RingHom.id_apply] }
  obtain ⟨w, hw⟩ := onto t
  have commutator (F : Module.End ℂ L)
      (hF : ∀ x y, F ⁅x,y⁆ = ⁅F x,y⁆ + ⁅x,F y⁆) (x : L) :
      LieAlgebra.ad ℂ L (F x) = F * LieAlgebra.ad ℂ L x - LieAlgebra.ad ℂ L x * F := by
    apply LinearMap.ext
    intro y
    change ⁅F x,y⁆ = F ⁅x,y⁆ - ⁅x,F y⁆
    rw [hF, add_sub_cancel_right]
  have pairing (F : Module.End ℂ L)
      (hF : ∀ x y, F ⁅x,y⁆ = ⁅F x,y⁆ + ⁅x,F y⁆) (x y : L) :
      K (F x) y = LinearMap.trace ℂ L (F * LieAlgebra.ad ℂ L ⁅x,y⁆) := by
    change LinearMap.trace ℂ L (LieAlgebra.ad ℂ L (F x) * LieAlgebra.ad ℂ L y) = _
    have had : LieAlgebra.ad ℂ L ⁅x,y⁆ =
        LieAlgebra.ad ℂ L x * LieAlgebra.ad ℂ L y -
        LieAlgebra.ad ℂ L y * LieAlgebra.ad ℂ L x :=
      commutator (LieAlgebra.ad ℂ L x) (fun a b => leibniz_lie x a b) y
    have cyclic : LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x * (F * LieAlgebra.ad ℂ L y)) =
        LinearMap.trace ℂ L ((F * LieAlgebra.ad ℂ L y) * LieAlgebra.ad ℂ L x) := by
      rw [LinearMap.trace_mul_comm]
    rw [commutator F hF x, had, sub_mul, mul_sub, map_sub, map_sub,
      mul_assoc F, mul_assoc (LieAlgebra.ad ℂ L x), cyclic, mul_assoc]
  have hwin (x : L) : ⁅w,x⁆ = D x := by
    apply hK
    apply LinearMap.ext
    intro y
    change K ((LieAlgebra.ad ℂ L w) x) y = K (D x) y
    rw [pairing (LieAlgebra.ad ℂ L w) (fun a b => leibniz_lie w a b), pairing D hD]
    exact DFunLike.congr_fun hw ⁅x,y⁆
  refine ⟨w, hwin, ?_⟩
  intro v hv
  apply hK
  have e : LieAlgebra.ad ℂ L v = LieAlgebra.ad ℂ L w :=
    LinearMap.ext fun x => (hv x).trans (hwin x).symm
  apply LinearMap.ext
  intro x
  change LinearMap.trace ℂ L (LieAlgebra.ad ℂ L v * LieAlgebra.ad ℂ L x) =
    LinearMap.trace ℂ L (LieAlgebra.ad ℂ L w * LieAlgebra.ad ℂ L x)
  rw [e]

end Killing

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

section Endomorphisms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Preservation of the bilinear bracket B. -/
def Preserves (B : E →L[ℂ] Op E) (T : Op E) : Prop :=
  ∀ x y, T (B x y) = B (T x) (T y)

/-- The complex-linear derivation identity. -/
def IsDerivation (B : E →L[ℂ] Op E) (D : Op E) : Prop :=
  ∀ x y, D (B x y) = B (D x) y + B x (D y)

/-- The invertible complex-linear bracket-preserving maps. -/
def automorphisms (B : E →L[ℂ] Op E) : Set (Op E) :=
  {T | Preserves B T ∧ ∃ U : Op E, Preserves B U ∧ T * U = 1 ∧ U * T = 1}

/-- The identity component in the ambient endomorphism space. -/
def identityAut (B : E →L[ℂ] Op E) : Set (Op E) :=
  {T | ∃ C : Set (Op E), IsPreconnected C ∧ C ⊆ automorphisms B ∧
    (1 : Op E) ∈ C ∧ T ∈ C}

/-- Tangent vectors at one, represented by velocities of holomorphic curve germs. -/
def LieAtOne (A : Set (Op E)) (D : Op E) : Prop :=
  ∃ c : ℂ → Op E, c 0 = 1 ∧ HasDerivAt c D 0 ∧ ContDiffAt ℂ 1 c 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), c z ∈ A

private theorem aut_mem {B : E →L[ℂ] Op E} {T : Op E}
    (h : T ∈ identityAut B) : T ∈ automorphisms B := by
  obtain ⟨_, _, sub, _, ht⟩ := h
  exact sub ht

private theorem preserves_mul {B : E →L[ℂ] Op E} {T U : Op E}
    (ht : Preserves B T) (hu : Preserves B U) : Preserves B (T * U) := by
  intro x y
  change T (U (B x y)) = B (T (U x)) (T (U y))
  rw [hu x y, ht (U x) (U y)]

/-- The equations defining bracket preservation before imposing invertibility. -/
private def defect (B : E →L[ℂ] Op E) (T : Op E) : E →L[ℂ] Op E :=
  let m := ContinuousLinearMap.compL ℂ E E E
  (m T).comp B - (m.flip T).comp (B.comp T)

private theorem defect_zero {B : E →L[ℂ] Op E} {T : Op E} (h : Preserves B T) :
    defect B T = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  exact sub_eq_zero.mpr (h x y)

private theorem defect_cd (B : E →L[ℂ] Op E) : ContDiff ℂ 1 (defect B) := by
  let m := ContinuousLinearMap.compL ℂ E E E
  have c : ContDiff ℂ 1 (fun _ : Op E => B) := contDiff_const
  exact (m.contDiff.clm_comp c).sub (m.flip.contDiff.clm_comp (c.clm_comp contDiff_id))

private theorem derivation_of_defect (B : E →L[ℂ] Op E) (D : Op E)
    (hd : fderiv ℂ (defect B) 1 D = 0) : IsDerivation B D := by
  intro x y
  have hi := hasFDerivAt_id (𝕜 := ℂ) (1 : Op E)
  have dx := hi.clm_apply (hasFDerivAt_const x (1 : Op E))
  have dy := hi.clm_apply (hasFDerivAt_const y (1 : Op E))
  have df := ((defect_cd B).differentiable (by simp) (1 : Op E)).hasFDerivAt
  have l := (df.clm_apply (hasFDerivAt_const x (1 : Op E))).clm_apply
    (hasFDerivAt_const y (1 : Op E))
  have r := (hi.clm_apply (hasFDerivAt_const (B x y) (1 : Op E))).sub
    ((B.hasFDerivAt.comp (1 : Op E) dx).clm_apply dy)
  have e := congrArg (fun p : Op E →L[ℂ] E => p D) (l.unique r)
  have o (v : E) : (1 : Op E) v = v := rfl
  simpa only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, zero_apply,
    Function.comp_apply, id_eq, hd, o, map_zero, add_zero, zero_add,
    sub_eq_zero, add_comm] using e.symm

private theorem tangent_is_derivation (B : E →L[ℂ] Op E) (D : Op E)
    (h : LieAtOne (identityAut B) D) : IsDerivation B D := by
  obtain ⟨c, h0, hc, _, hm⟩ := h
  have df : HasFDerivAt (defect B) (fderiv ℂ (defect B) 1) (c 0) := by
    rw [h0]
    exact ((defect_cd B).differentiable (by simp) _).hasFDerivAt
  have hz : HasDerivAt (defect B ∘ c) 0 (0 : ℂ) := by
    apply (hasDerivAt_const (0 : ℂ) (0 : E →L[ℂ] Op E)).congr_of_eventuallyEq
    filter_upwards [hm] with z hz
    exact defect_zero (aut_mem hz).1
  exact derivation_of_defect B D ((df.comp_hasDerivAt 0 hc).unique hz)

private theorem tangent_of_parameter (B : E →L[ℂ] Op E) (a : E → Op E)
    (a0 : a 0 = 1) (ca : ContDiffAt ℂ 1 a 0) (da : HasFDerivAt a B 0)
    (ha : ∀ x, a x ∈ identityAut B) (x : E) : LieAtOne (identityAut B) (B x) := by
  let l : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight x
  have dl : HasDerivAt l x (0 : ℂ) := by
    have h : HasDerivAt l (l 1) (0 : ℂ) := l.hasFDerivAt.hasDerivAt
    have e : l 1 = x := by
      change (1 : ℂ) • x = x
      rw [one_smul]
    rwa [e] at h
  have d : HasFDerivAt a B (l 0) := by rw [map_zero]; exact da
  have c : ContDiffAt ℂ 1 a (l 0) := by rw [map_zero]; exact ca
  exact ⟨a ∘ l, by simp [a0], d.comp_hasDerivAt 0 dl,
    c.comp 0 l.contDiff.contDiffAt, Eventually.of_forall fun z => ha _⟩

end Endomorphisms

section InverseFunction

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

private theorem linear_retraction (D : V →L[ℂ] W) (hin : Function.Injective D) :
    ∃ P : W →L[ℂ] V, ∀ x, P (D x) = x := by
  have hker : LinearMap.ker D.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    exact hin
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (f := D.toLinearMap) hker
  refine ⟨p.toContinuousLinearMap, ?_⟩
  intro x
  first
  | exact DFunLike.congr_fun hp x
  | exact hp x

/-- Project an injective derivative onto its domain. The resulting square
map has identity derivative, so its local inverse is complex C¹. -/
private theorem projected_chart (f : V → W) (x : V) (D : V →L[ℂ] W)
    (P : W →L[ℂ] V) (cf : ContDiffAt ℂ 1 f x) (df : HasFDerivAt f D x)
    (hp : ∀ v, P (D v) = v) :
    ∃ e : OpenPartialHomeomorph V V, (⇑e) = P ∘ f ∧ x ∈ e.source ∧
      ContDiffAt ℂ 1 e.symm (P (f x)) := by
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let R := ContinuousLinearEquiv.refl ℂ V
  have d : HasFDerivAt (P ∘ f) (R : V →L[ℂ] V) x := by
    have h : P.comp D = (R : V →L[ℂ] V) :=
      ContinuousLinearMap.ext fun v => hp v
    rw [← h]
    exact P.hasFDerivAt.comp x df
  have c : ContDiffAt ℂ 1 (P ∘ f) x := P.contDiff.contDiffAt.comp x cf
  exact ⟨c.toOpenPartialHomeomorph (P ∘ f) d one_ne_zero, rfl,
    c.mem_toOpenPartialHomeomorph_source d one_ne_zero,
    c.to_localInverse d one_ne_zero⟩

private theorem injective_near (f : V → W) (x : V) (cf : ContDiffAt ℂ 1 f x)
    (hi : Function.Injective (fderiv ℂ f x)) :
    ∃ U : Set V, U ∈ 𝓝 x ∧ Set.InjOn f U := by
  obtain ⟨P, hp⟩ := linear_retraction _ hi
  obtain ⟨e, he, hx, _⟩ := projected_chart f x _ P cf
    (cf.differentiableAt (by simp)).hasFDerivAt hp
  refine ⟨e.source, e.open_source.mem_nhds hx, ?_⟩
  intro a ha b hb h
  apply e.injOn ha hb
  rw [he]
  exact congrArg P h

/-- The projection onto inner directions together with the bracket equations
has injective derivative at one. It distinguishes nearby endomorphisms. -/
private theorem equations_injective (B : V →L[ℂ] Op V)
    (inner : ∀ D, IsDerivation B D → ∃! x, B x = D)
    (P : Op V →L[ℂ] V) (hp : ∀ x, P (B x) = x) :
    ∃ U : Set (Op V), U ∈ 𝓝 (1 : Op V) ∧
      Set.InjOn (fun T => (P T, defect B T)) U := by
  let f := fun T : Op V => (P T, defect B T)
  have cf : ContDiff ℂ 1 f := P.contDiff.prodMk (defect_cd B)
  have df := P.hasFDerivAt.prodMk
    (((defect_cd B).differentiable (by simp) (1 : Op V)).hasFDerivAt)
  have hzero (D : Op V) (h : fderiv ℂ f 1 D = 0) : D = 0 := by
    change fderiv ℂ (fun T => (P T, defect B T)) 1 D = 0 at h
    rw [df.fderiv] at h
    have h₁ : P D = 0 := congrArg Prod.fst h
    have h₂ : fderiv ℂ (defect B) 1 D = 0 := congrArg Prod.snd h
    obtain ⟨x, hx, _⟩ := inner D (derivation_of_defect B D h₂)
    rw [← hx, hp] at h₁
    rw [← hx, h₁, map_zero]
  apply injective_near f 1 cf.contDiffAt
  intro x y h
  exact sub_eq_zero.mp (hzero (x - y) (by rw [map_sub, h, sub_self]))

/-- A projected inverse function chart recovers all nearby automorphisms.
The defect equations ensure that the recovered map is the original one. -/
private theorem local_parameter (B : V →L[ℂ] Op V) (hin : Function.Injective B)
    (inner : ∀ D, IsDerivation B D → ∃! x, B x = D)
    (a : V → Op V) (a0 : a 0 = 1) (ca : ContDiffAt ℂ 1 a 0)
    (da : HasFDerivAt a B 0) (pres : ∀ x, Preserves B (a x)) :
    ∃ s : Op V → V, s 1 = 0 ∧ ContDiffAt ℂ 1 s 1 ∧
      (∀ᶠ T in 𝓝 (1 : Op V), ContinuousAt s T) ∧
      (∀ᶠ T in 𝓝 (1 : Op V), Preserves B T → a (s T) = T) ∧
      ∀ᶠ x in 𝓝 (0 : V), s (a x) = x := by
  obtain ⟨P, hp⟩ := linear_retraction B hin
  obtain ⟨e, he, hz, de⟩ := projected_chart a 0 B P ca da hp
  have eo : e 0 = P 1 := by rw [he]; exact congrArg P a0
  have ho : P 1 ∈ e.target := by rw [← eo]; exact e.map_source hz
  let s := e.symm ∘ P
  have s1 : s 1 = 0 := by
    change e.symm (P 1) = 0
    rw [← eo, e.left_inv hz]
  have ds : ContDiffAt ℂ 1 s (1 : Op V) := by
    rw [a0] at de
    exact de.comp 1 P.contDiff.contDiffAt
  have ht : ∀ᶠ T in 𝓝 (1 : Op V), P T ∈ e.target :=
    (P.continuous.tendsto 1).eventually (e.open_target.mem_nhds ho)
  have cs : ∀ᶠ T in 𝓝 (1 : Op V), ContinuousAt s T := by
    filter_upwards [ht] with T hT
    exact (e.symm.continuousAt hT).tendsto.comp (P.continuous.tendsto T)
  have lim : Tendsto (a ∘ s) (𝓝 (1 : Op V)) (𝓝 1) := by
    have ts : Tendsto s (𝓝 (1 : Op V)) (𝓝 0) := by
      simpa only [s1] using ds.continuousAt.tendsto
    have ta : Tendsto a (𝓝 (0 : V)) (𝓝 1) := by
      simpa only [a0] using ca.continuousAt.tendsto
    exact ta.comp ts
  obtain ⟨U, hU, inj⟩ := equations_injective B inner P hp
  refine ⟨s, s1, ds, cs, ?_, ?_⟩
  · filter_upwards [ht, hU, lim.eventually hU] with T hT hu hv
    intro h
    apply inj hv hu
    apply Prod.ext
    · have er := e.right_inv hT
      rw [he] at er
      exact er
    · change defect B (a (s T)) = defect B T
      rw [defect_zero (pres _), defect_zero h]
  · filter_upwards [e.open_source.mem_nhds hz] with x hx
    have el := e.left_inv hx
    rw [he] at el
    exact el

end InverseFunction

section TopologicalArgument

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group G] [TopologicalSpace G]

/-- Every target point has a relative open neighborhood evenly covered by F.
The sheets are indexed by its fiber. The inverse on each sheet extends to
a complex C¹ map near the base point in the ambient endomorphism space. -/
def CoveringSheets [ChartedSpace E G] (F : G → Op E) (A : Set (Op E)) : Prop :=
  Continuous F ∧ ∀ t ∈ A, ∃ W : Set (Op E), IsOpen W ∧ t ∈ W ∧
    ∃ U : G → Set G, ∃ σ : G → Op E → G,
      (∀ g, F g = t → g ∈ U g ∧ IsOpen (U g) ∧ ContinuousOn (σ g) (W ∩ A) ∧
        ContMDiffAt 𝓘(ℂ, Op E) 𝓘(ℂ, E) 1 (σ g) t ∧
        (∀ x ∈ U g, F x ∈ W ∩ A ∧ σ g (F x) = x) ∧
        (∀ r ∈ W ∩ A, σ g r ∈ U g ∧ F (σ g r) = r)) ∧
      ∀ x, F x ∈ W → ∃! g, F g = t ∧ x ∈ U g

private def LocalSection [ChartedSpace E G] (F : G →* Op E) (B : E →L[ℂ] Op E) : Prop :=
  ∃ s : Op E → G, s 1 = 1 ∧ ContMDiffAt 𝓘(ℂ, Op E) 𝓘(ℂ, E) 1 s 1 ∧
    (∀ᶠ T in 𝓝 (1 : Op E), ContinuousAt s T ∧ (Preserves B T → F (s T) = T)) ∧
    ∀ᶠ x in 𝓝 (1 : G), s (F x) = x

private theorem propagate {X : Type*} [TopologicalSpace X]
    (C : Set X) (hc : IsPreconnected C) (p : X → Prop)
    (hp : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, y ∈ C → (p y ↔ p x))
    {a b : X} (ha : a ∈ C) (hb : b ∈ C) (pa : p a) : p b := by
  let U := {x | x ∈ C → p x}
  let V := {x | x ∈ C → ¬p x}
  have pos (x) (hx : x ∈ C) (h : p x) : x ∈ interior U := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hp x hx] with y hy
    exact fun hcy => (hy hcy).mpr h
  have neg (x) (hx : x ∈ C) (h : ¬p x) : x ∈ interior V := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hp x hx] with y hy
    exact fun hcy py => h ((hy hcy).mp py)
  have cover : C ⊆ interior U ∪ interior V := by
    intro x hx
    by_cases h : p x
    · exact Or.inl (pos x hx h)
    · exact Or.inr (neg x hx h)
  by_contra h
  obtain ⟨z, hz, hu, hv⟩ := hc (interior U) (interior V) isOpen_interior
    isOpen_interior cover ⟨a, ha, pos a ha pa⟩ ⟨b, hb, neg b hb h⟩
  have u : z ∈ U := interior_subset hu
  have v : z ∈ V := interior_subset hv
  exact v hz (u hz)

variable [ConnectedSpace G]

private theorem image_in_component (F : G →* Op E) (B : E →L[ℂ] Op E)
    (cf : Continuous F) (ha : ∀ g, F g ∈ automorphisms B) :
    Set.range F ⊆ identityAut B := by
  intro T hT
  refine ⟨Set.range F, isPreconnected_range cf, ?_, ⟨1, map_one F⟩, hT⟩
  rintro _ ⟨g, rfl⟩
  exact ha g

variable [ChartedSpace E G]

/-- The locally open image fills the connected component of one. -/
private theorem image_component (F : G →* Op E) (B : E →L[ℂ] Op E)
    (cf : Continuous F) (ha : ∀ g, F g ∈ automorphisms B)
    (hs : LocalSection F B) : Set.range F = identityAut B := by
  obtain ⟨s, _, _, hr, _⟩ := hs
  apply Set.Subset.antisymm
  · exact image_in_component F B cf ha
  · rintro T ⟨C, hc, sub, one, hT⟩
    refine propagate C hc (fun t => t ∈ Set.range F) ?_ one hT ⟨1, map_one F⟩
    intro t ht
    obtain ⟨_, w, hw, htw, hwt⟩ := sub ht
    have cm : Continuous (fun r : Op E => w * r) := continuous_const.mul continuous_id
    have lim : Tendsto (fun r : Op E => w * r) (𝓝 t) (𝓝 1) := by
      rw [← hwt]
      exact cm.tendsto t
    filter_upwards [lim.eventually hr] with r hr'
    intro hrc
    let x := s (w * r)
    have hx : F x = w * r := hr'.2 (preserves_mul hw (sub hrc).1)
    have eq : t * F x = r := by rw [hx, ← mul_assoc, htw, one_mul]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y * x⁻¹, ?_⟩
      rw [map_mul, hy, ← eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    · rintro ⟨y, hy⟩
      exact ⟨y * x, by rw [map_mul, hy, eq]⟩

variable [IsTopologicalGroup G]

/-- Conjugating an element of the discrete kernel produces a locally
unchanging commutator. Connectedness forces this commutator to be one. -/
private theorem kernel_central (F : G →* Op E) (B : E →L[ℂ] Op E)
    (hs : LocalSection F B) {g : G} (hg : F g = 1) : g ∈ Subgroup.center G := by
  obtain ⟨s, s1, _, _, hl⟩ := hs
  have invone {x : G} (hx : F x = 1) : F (x⁻¹) = 1 := by
    have h : F x * F (x⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rwa [hx, one_mul] at h
  let c := fun x : G => g * x * g⁻¹ * x⁻¹
  have cc : Continuous c := by
    unfold c
    exact ((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv
  have hc (x : G) : F (c x) = 1 := by
    unfold c
    rw [map_mul, map_mul, map_mul, hg, invone hg, one_mul, mul_one,
      ← map_mul, mul_inv_cancel, map_one]
  have loc (x : G) : ∀ᶠ y in 𝓝 x, c y = c x := by
    have ct : Continuous (fun y => c y * (c x)⁻¹) := cc.mul continuous_const
    have lim : Tendsto (fun y => c y * (c x)⁻¹) (𝓝 x) (𝓝 1) := by
      simpa only [mul_inv_cancel] using ct.tendsto x
    filter_upwards [lim.eventually hl] with y hy
    change s (F (c y * (c x)⁻¹)) = c y * (c x)⁻¹ at hy
    rw [map_mul, hc, invone (hc x), one_mul, s1] at hy
    calc
      c y = c y * (c x)⁻¹ * c x := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = c x := by rw [← hy, one_mul]
  apply Subgroup.mem_center_iff.mpr
  intro x
  have h : c x = 1 := by
    refine propagate Set.univ isPreconnected_univ (fun y => c y = 1) ?_
      (Set.mem_univ (1 : G)) (Set.mem_univ x) (by simp [c])
    intro z _
    filter_upwards [loc z] with y hy
    intro _
    rw [hy]
  have e := congrArg (fun y : G => y * x) h
  change g * x * g⁻¹ * x⁻¹ * x = 1 * x at e
  rw [mul_assoc, inv_mul_cancel, mul_one, one_mul] at e
  calc
    x * g = g * x * g⁻¹ * g := congrArg (fun y => y * g) e.symm
    _ = g * x := by rw [mul_assoc, inv_mul_cancel, mul_one]

/-- Translate the local inverse to every point of the target and every
point of its fiber. The inverse formula also proves uniqueness of each sheet. -/
private theorem translated_sheets [LieGroup 𝓘(ℂ, E) ⊤ G]
    (F : G →* Op E) (B : E →L[ℂ] Op E)
    (cf : Continuous F) (im : Set.range F = identityAut B) (hs : LocalSection F B) :
    CoveringSheets F (identityAut B) := by
  obtain ⟨s, s1, ds, hr, hl⟩ := hs
  have mem (x : G) : F x ∈ identityAut B := by rw [← im]; exact ⟨x, rfl⟩
  let U := interior {x : G | s (F x) = x}
  have ou : IsOpen U := isOpen_interior
  have u1 : (1 : G) ∈ U := mem_interior_iff_mem_nhds.mpr hl
  have left {x : G} (hx : x ∈ U) : s (F x) = x := interior_subset hx
  refine ⟨cf, ?_⟩
  intro t ht
  obtain ⟨_, w, hw, htw, hwt⟩ := aut_mem ht
  let l := fun r : Op E => s (w * r)
  have lt : l t = 1 := by unfold l; rw [hwt, s1]
  have dl : ContMDiffAt 𝓘(ℂ, Op E) 𝓘(ℂ, E) 1 l t := by
    let M := ContinuousLinearMap.compL ℂ E E E w
    have hM : M t = 1 := hwt
    have dM : ContDiff ℂ 1 M := M.contDiff
    have dt : ContMDiffAt 𝓘(ℂ, Op E) 𝓘(ℂ, E) 1 s (M t) := by
      rw [hM]
      exact ds
    exact dt.comp t dM.contDiffAt.contMDiffAt
  have cm : Continuous (fun r : Op E => w * r) := continuous_const.mul continuous_id
  have lim : Tendsto (fun r : Op E => w * r) (𝓝 t) (𝓝 1) := by
    rw [← hwt]
    exact cm.tendsto t
  have near : ∀ᶠ r in 𝓝 t, ContinuousAt l r ∧
      (r ∈ identityAut B → t * F (l r) = r) := by
    filter_upwards [lim.eventually hr] with r h
    refine ⟨h.1.tendsto.comp (cm.tendsto r), ?_⟩
    intro hA
    change t * F (s (w * r)) = r
    rw [h.2 (preserves_mul hw (aut_mem hA).1), ← mul_assoc, htw, one_mul]
  have small : ∀ᶠ r in 𝓝 t, l r ∈ U :=
    near.self_of_nhds.1.tendsto.eventually (ou.mem_nhds (by rw [lt]; exact u1))
  let W := interior {r | ContinuousAt l r ∧
    (r ∈ identityAut B → t * F (l r) = r) ∧ l r ∈ U}
  have ow : IsOpen W := isOpen_interior
  have tw : t ∈ W := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near, small] with r h hu
    exact ⟨h.1, h.2, hu⟩
  have good {r} (h : r ∈ W) : ContinuousAt l r ∧
      (r ∈ identityAut B → t * F (l r) = r) ∧ l r ∈ U := interior_subset h
  let sheet := fun g : G => {x : G | F x ∈ W ∧ g⁻¹ * x ∈ U}
  let σ := fun (g : G) (r : Op E) => g * l r
  have inverse {g x : G} (hg : F g = t) (hx : x ∈ sheet g) : σ g (F x) = x := by
    have eg : w = F (g⁻¹) := by
      calc
        w = w * (t * F (g⁻¹)) := by rw [← hg, ← map_mul, mul_inv_cancel, map_one, mul_one]
        _ = F (g⁻¹) := by rw [← mul_assoc, hwt, one_mul]
    change g * s (w * F x) = x
    rw [eg, ← map_mul, left hx.2, ← mul_assoc, mul_inv_cancel, one_mul]
  refine ⟨W, ow, tw, sheet, σ, ?_, ?_⟩
  · intro g hg
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by rw [hg]; exact tw, by rw [inv_mul_cancel]; exact u1⟩
    · exact (ow.preimage cf).inter (ou.preimage
        (show Continuous (fun x : G => g⁻¹ * x) from continuous_const.mul continuous_id))
    · intro r hr'
      have c : ContinuousAt (fun z => g * l z) r := continuousAt_const.mul (good hr'.1).1
      exact c.continuousWithinAt
    · have cg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun h : G => g * h) (l t) :=
        ((contMDiff_mul_left (I := 𝓘(ℂ, E)) (a := g) (n := ⊤)) (l t)).of_le le_top
      exact cg.comp t dl
    · intro x hx
      exact ⟨⟨hx.1, mem x⟩, inverse hg hx⟩
    · intro r hr'
      have law : F (σ g r) = r := by
        change F (g * l r) = r
        rw [map_mul, hg]
        exact (good hr'.1).2.1 hr'.2
      refine ⟨⟨?_, ?_⟩, law⟩
      · rw [law]
        exact hr'.1
      · change g⁻¹ * (g * l r) ∈ U
        rw [← mul_assoc, inv_mul_cancel, one_mul]
        exact (good hr'.1).2.2
  · intro x hx
    have h := (good hx).2.1 (mem x)
    let g := x * (l (F x))⁻¹
    have hg : F g = t := by
      calc
        F g = F x * F ((l (F x))⁻¹) := map_mul F _ _
        _ = (t * F (l (F x))) * F ((l (F x))⁻¹) :=
          congrArg (fun q => q * F ((l (F x))⁻¹)) h.symm
        _ = t := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    refine ⟨g, ⟨hg, hx, ?_⟩, ?_⟩
    · change (x * (l (F x))⁻¹)⁻¹ * x ∈ U
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      exact (good hx).2.2
    · rintro z ⟨hz, hzx⟩
      calc
        z = z * l (F x) * (l (F x))⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
        _ = g := congrArg (fun v => v * (l (F x))⁻¹) (inverse hz hzx)

end TopologicalArgument

section CoordinateCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def leftD (m : E × E → E) (x : E) : Op E :=
  (fderiv ℂ m (x, 0)).comp (ContinuousLinearMap.inr ℂ E E)

private def rightD (m : E × E → E) (x : E) : Op E :=
  (fderiv ℂ m (0, x)).comp (ContinuousLinearMap.inl ℂ E E)

private theorem slice_left (m : E × E → E) (x : E)
    (h : DifferentiableAt ℂ m (x, 0)) :
    HasFDerivAt (fun y => m (x,y)) (leftD m x) 0 := by
  have i : HasFDerivAt (fun y : E => (x,y)) (ContinuousLinearMap.inr ℂ E E) 0 :=
    (hasFDerivAt_const x (0 : E)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
  exact h.hasFDerivAt.comp 0 i

private theorem slice_right (m : E × E → E) (x : E)
    (h : DifferentiableAt ℂ m (0, x)) :
    HasFDerivAt (fun y => m (y,x)) (rightD m x) 0 := by
  have i : HasFDerivAt (fun y : E => (y,x)) (ContinuousLinearMap.inl ℂ E E) 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).prodMk (hasFDerivAt_const x (0 : E))
  exact h.hasFDerivAt.comp 0 i

private theorem near_differentiable (m : E × E → E) (h : ContDiffAt ℂ 2 m (0,0)) :
    ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ m (x,0) ∧ DifferentiableAt ℂ m (0,x) := by
  have hn : ∀ᶠ p in 𝓝 ((0 : E), (0 : E)), ContDiffAt ℂ 2 m p :=
    h.eventually (by norm_num)
  have hd := hn.mono fun p hp => hp.differentiableAt (by norm_num)
  have l := (ContinuousLinearMap.inl ℂ E E).continuous.tendsto (0 : E)
  have r := (ContinuousLinearMap.inr ℂ E E).continuous.tendsto (0 : E)
  exact (l.eventually hd).and (r.eventually hd)

private theorem partial_cd (m : E × E → E) (h : ContDiffAt ℂ 2 m (0,0)) :
    ContDiffAt ℂ 1 (leftD m) 0 ∧ ContDiffAt ℂ 1 (rightD m) 0 := by
  have d : ContDiffAt ℂ 1 (fderiv ℂ m) (0,0) := h.fderiv_right (by norm_num)
  have along (i : E →L[ℂ] E × E) :
      ContDiffAt ℂ 1 (fun z => fderiv ℂ m (i z)) 0 := by
    have di : ContDiffAt ℂ 1 (fderiv ℂ m) (i 0) := by
      rw [map_zero]
      exact d
    exact di.comp 0 i.contDiff.contDiffAt
  have cl : ContDiffAt ℂ 1 (fun _ : E => ContinuousLinearMap.inl ℂ E E) 0 := contDiffAt_const
  have cr : ContDiffAt ℂ 1 (fun _ : E => ContinuousLinearMap.inr ℂ E E) 0 := contDiffAt_const
  exact ⟨(along (ContinuousLinearMap.inl ℂ E E)).clm_comp cr,
    (along (ContinuousLinearMap.inr ℂ E E)).clm_comp cl⟩

private theorem mixed (m : E × E → E) (h : ContDiffAt ℂ 2 m (0,0)) (x y : E) :
    fderiv ℂ (fun z => rightD m z y) 0 x = fderiv ℂ (fun z => leftD m z x) 0 y := by
  have d : ContDiffAt ℂ 1 (fderiv ℂ m) (0,0) := h.fderiv_right (by norm_num)
  have eval (i : E →L[ℂ] E × E) (q : E × E) (v : E) :
      fderiv ℂ (fun z => fderiv ℂ m (i z) q) 0 v =
        fderiv ℂ (fderiv ℂ m) (0,0) (i v) q := by
    have hi : HasFDerivAt (fderiv ℂ m) (fderiv ℂ (fderiv ℂ m) (0,0)) (i 0) := by
      rw [map_zero]
      exact (d.differentiableAt (by simp)).hasFDerivAt
    have he := (hi.comp (0 : E) i.hasFDerivAt).clm_apply (hasFDerivAt_const q (0 : E))
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.flip_apply, zero_apply, map_zero,
      zero_add, add_zero] using congrArg (fun A : Op E => A v) he.fderiv
  have hs := h.isSymmSndFDerivAt (by norm_num) (0,x) (y,0)
  exact (eval (ContinuousLinearMap.inr ℂ E E) (y,0) x).trans
    (hs.trans (eval (ContinuousLinearMap.inl ℂ E E) (0,x) y).symm)

/-- Differentiating the identity between left translation and right
translation followed by conjugation gives the invariant-field bracket. -/
private theorem adjoint_derivative (m : E × E → E) (a : E → Op E)
    (hm : ContDiffAt ℂ 2 m (0,0)) (ha : ContDiffAt ℂ 1 a 0)
    (a0 : a 0 = 1) (l0 : leftD m 0 = 1) (r0 : rightD m 0 = 1)
    (eq : ∀ᶠ z in 𝓝 (0 : E), rightD m z * a z = leftD m z) (x y : E) :
    fderiv ℂ a 0 x y = VectorField.lieBracket ℂ (fun z => leftD m z x)
      (fun z => leftD m z y) 0 := by
  have dr := ((partial_cd m hm).2.differentiableAt (by simp)).hasFDerivAt
  have da := (ha.differentiableAt (by simp)).hasFDerivAt
  have dy := hasFDerivAt_const (𝕜 := ℂ) y (0 : E)
  have de : (fun z => leftD m z y) =ᶠ[𝓝 (0 : E)] (fun z => rightD m z (a z y)) := by
    filter_upwards [eq] with z hz
    exact DFunLike.congr_fun hz.symm y
  have d₁ := congrArg (fun p : Op E => p x)
    ((dr.clm_apply (da.clm_apply dy)).congr_of_eventuallyEq de).fderiv
  have d₂ := congrArg (fun p : Op E => p x) (dr.clm_apply dy).fderiv
  have o (v : E) : (1 : Op E) v = v := rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, zero_add, r0, a0, o] at d₁ d₂
  change fderiv ℂ a 0 x y = fderiv ℂ (fun z => leftD m z y) 0 (leftD m 0 x) -
    fderiv ℂ (fun z => leftD m z x) 0 (leftD m 0 y)
  rw [l0, o, o, ← mixed m hm x y, d₁, d₂]
  abel

end CoordinateCalculus

section LieGroupGeometry

variable (G : ComplexManifold.{u}) [Group G.carrier]
  [LieGroup 𝓘(ℂ, G.model) ⊤ G.carrier]

private theorem group_topology : IsTopologicalGroup G.carrier := by
  exact { continuous_mul := (contMDiff_mul (I := 𝓘(ℂ, G.model)) (n := ⊤)).continuous
          continuous_inv := (contMDiff_inv (I := 𝓘(ℂ, G.model)) (n := ⊤)).continuous }

private theorem smooth_group : LieGroup 𝓘(ℂ, G.model) ∞ G.carrier := by
  infer_instance

/-- Semisimplicity of the intrinsic tangent Lie algebra of G. -/
def SemisimpleAtIdentity : Prop := by
  letI := group_topology G
  letI := smooth_group G
  letI : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ G.model
  exact LieAlgebra.IsSemisimple ℂ (GroupLieAlgebra 𝓘(ℂ, G.model) G.carrier)

private theorem encode_one : encode G (1 : G.carrier) 1 = 0 := by simp [encode]

private theorem decode_encode_near :
    ∀ᶠ g in 𝓝 (1 : G.carrier), decode G 1 (encode G 1 g) = g := by
  let e := chartAt G.model (1 : G.carrier)
  have h : (1 : G.carrier) ∈ e.source := mem_chart_source G.model _
  filter_upwards [e.open_source.mem_nhds h] with g hg
  change e.symm (e g - e 1 + e 1) = g
  rw [sub_add_cancel, e.left_inv hg]

private theorem decode_regular :
    ∀ᶠ z in 𝓝 (0 : G.model), ContinuousAt (decode G 1) z ∧ encode G 1 (decode G 1 z) = z := by
  let e := chartAt G.model (1 : G.carrier)
  have h : (1 : G.carrier) ∈ e.source := mem_chart_source G.model _
  have ca : Continuous (fun z : G.model => z + e 1) := continuous_id.add continuous_const
  have ta : Tendsto (fun z : G.model => z + e 1) (𝓝 0) (𝓝 (e 1)) := by
    simpa only [zero_add] using ca.tendsto 0
  filter_upwards [ta.eventually (e.open_target.mem_nhds (e.map_source h))] with z hz
  refine ⟨?_, ?_⟩
  · exact (e.symm.continuousAt hz).tendsto.comp (ca.tendsto z)
  · change e (e.symm (z + e 1)) - e 1 = z
    rw [e.right_inv hz, add_sub_cancel_right]

private theorem encode_regular : ContMDiffAt 𝓘(ℂ, G.model) 𝓘(ℂ, G.model) ⊤
    (encode G 1) (1 : G.carrier) := by
  let e := chartAt G.model (1 : G.carrier)
  have h : (1 : G.carrier) ∈ e.source := mem_chart_source G.model _
  have ce : ContMDiffOn 𝓘(ℂ, G.model) 𝓘(ℂ, G.model) ⊤ e e.source := contMDiffOn_chart
  have sub : ContMDiffAt 𝓘(ℂ, G.model) 𝓘(ℂ, G.model) ⊤
      (fun z : G.model => z - e 1) (e 1) := (contDiffAt_id.sub contDiffAt_const).contMDiffAt
  exact sub.comp 1 ((ce 1 h).contMDiffAt (e.open_source.mem_nhds h))

private def chartConj (p : G.model × G.model) : G.model :=
  conjugationInChart (G := G) (decode G 1 p.1) p.2

private theorem coordinates_cd :
    ContDiffAt ℂ 2 (localMul G) (0,0) ∧ ContDiffAt ℂ 2 (chartConj G) (0,0) := by
  letI := group_topology G
  have hd := decode_contMDiffAt_zero G (1 : G.carrier)
  have pull (p : G.model × G.model → G.model)
      (hp : ContDiffAt ℂ ⊤ p (0,0)) (p0 : p (0,0) = 0) :
      ContMDiffAt 𝓘(ℂ, G.model × G.model) 𝓘(ℂ, G.model) ⊤
        (decode G 1 ∘ p) (0,0) := by
    have d : ContMDiffAt 𝓘(ℂ, G.model) 𝓘(ℂ, G.model) ⊤
        (decode G 1) (p (0,0)) := by
      rw [p0]
      exact hd
    exact d.comp (0,0) hp.contMDiffAt
  have hx := pull Prod.fst contDiffAt_fst rfl
  have hy := pull Prod.snd contDiffAt_snd rfl
  have push {f : G.model × G.model → G.carrier}
      (hf : ContMDiffAt 𝓘(ℂ, G.model × G.model) 𝓘(ℂ, G.model) ⊤ f (0,0))
      (h0 : f (0,0) = 1) : ContDiffAt ℂ 2 (encode G 1 ∘ f) (0,0) := by
    have he : ContMDiffAt 𝓘(ℂ, G.model) 𝓘(ℂ, G.model) ⊤ (encode G 1) (f (0,0)) := by
      rw [h0]
      exact encode_regular G
    exact (contMDiffAt_iff_contDiffAt.mp (he.comp (0,0) hf)).of_le le_top
  have hp : ContMDiffAt 𝓘(ℂ, G.model × G.model) 𝓘(ℂ, G.model) ⊤
      (fun p : G.model × G.model => decode G 1 p.1 * decode G 1 p.2) (0,0) := hx.mul hy
  have hc : ContMDiffAt 𝓘(ℂ, G.model × G.model) 𝓘(ℂ, G.model) ⊤
      (fun p : G.model × G.model => decode G 1 p.1 * decode G 1 p.2 * (decode G 1 p.1)⁻¹)
      (0,0) := hp.mul hx.inv
  exact ⟨push hp (by simp [decode_zero]), push hc (by simp [decode_zero])⟩

/-- The coordinate model of the differential at the identity. Both tangent
fibers have underlying vector space G.model. -/
private def differentialOne (f : G.carrier → G.carrier) : Op G.model :=
  mfderiv 𝓘(ℂ, G.model) 𝓘(ℂ, G.model) f 1

/-- Use the existing conjugation calculation with a fixed endomorphism
codomain, making the tangent-space identifications explicit. -/
private theorem differential_conj (g : G.carrier) :
    HasFDerivAt (conjugationInChart (G := G) g)
      (differentialOne G (fun h => MulAut.conj g h)) (0 : G.model) :=
  conjugationInChart_derivative (G := G) g

variable [IsTopologicalGroup G.carrier]

private theorem conj_tendsto (g : G.carrier) :
    Tendsto (fun x => MulAut.conj g (decode G 1 x)) (𝓝 (0 : G.model)) (𝓝 1) := by
  have h : ContinuousAt (fun x => g * decode G 1 x * g⁻¹) (0 : G.model) :=
    (continuousAt_const.mul (decode_contMDiffAt_zero G 1).continuousAt).mul continuousAt_const
  simpa only [MulAut.conj_apply, decode_zero, mul_one, mul_inv_cancel] using h.tendsto

/-- The adjoint homomorphism obtained by differentiating conjugation. -/
private def representation : G.carrier →* Op G.model where
  toFun g := differentialOne G (fun h => MulAut.conj g h)
  map_one' := by
    have h : HasFDerivAt (conjugationInChart (G := G) (1 : G.carrier))
        (1 : Op G.model) (0 : G.model) := by
      apply (hasFDerivAt_id (𝕜 := ℂ) (0 : G.model)).congr_of_eventuallyEq
      filter_upwards [decode_regular G] with z hz
      simpa only [conjugationInChart, MulAut.conj_apply, one_mul, inv_one, mul_one, id_eq]
        using hz.2
    exact (differential_conj G 1).unique h
  map_mul' g h := by
    have dg : HasFDerivAt (conjugationInChart (G := G) g)
        (differentialOne G (fun z => MulAut.conj g z))
        (conjugationInChart (G := G) h 0) := by
      rw [conjugationInChart_zero]
      exact differential_conj G g
    have d := dg.comp (0 : G.model) (differential_conj G h)
    have eq : conjugationInChart (G := G) (g * h) =ᶠ[𝓝 (0 : G.model)]
        conjugationInChart (G := G) g ∘ conjugationInChart (G := G) h := by
      filter_upwards [(conj_tendsto G h).eventually (decode_encode_near G)] with z hz
      change encode G 1 (MulAut.conj (g * h) (decode G 1 z)) =
        encode G 1 (MulAut.conj g (decode G 1 (encode G 1 (MulAut.conj h (decode G 1 z)))))
      rw [hz]
      simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]
    exact (differential_conj G (g * h)).unique (d.congr_of_eventuallyEq eq)

private def chartRep (x : G.model) : Op G.model := representation G (decode G 1 x)

private theorem chartRep_zero : chartRep G 0 = 1 := by
  unfold chartRep
  rw [decode_zero, map_one]

private theorem chartRep_cd : ContDiffAt ℂ 1 (chartRep G) 0 := by
  have h := (coordinates_cd G).2
  apply (partial_cd (chartConj G) h).1.congr_of_eventuallyEq
  filter_upwards [near_differentiable (chartConj G) h] with x hx
  exact (differential_conj G (decode G 1 x)).unique
    (slice_left (chartConj G) x hx.1)

private def infinitesimal : G.model →L[ℂ] Op G.model := fderiv ℂ (chartRep G) 0

private theorem chartRep_fd : HasFDerivAt (chartRep G) (infinitesimal G) 0 :=
  ((chartRep_cd G).differentiableAt (by simp)).hasFDerivAt

/-- The differential of the adjoint homomorphism is the intrinsic adjoint
Lie algebra map, with the left-invariant vector field convention. -/
private theorem infinitesimal_apply
    (x y : GroupLieAlgebra 𝓘(ℂ, G.model) G.carrier) :
    infinitesimal G x y = (⁅x,y⁆ : GroupLieAlgebra 𝓘(ℂ, G.model) G.carrier) := by
  let m := localMul G
  have hm : ContDiffAt ℂ 2 m (0,0) := (coordinates_cd G).1
  have h0 := hm.differentiableAt (by norm_num)
  have l0 : leftD m 0 = 1 := by
    apply (slice_left m 0 h0).unique
    apply (hasFDerivAt_id (𝕜 := ℂ) (0 : G.model)).congr_of_eventuallyEq
    filter_upwards [decode_regular G] with z hz
    change encode G 1 (decode G 1 0 * decode G 1 z) = z
    rw [decode_zero, one_mul, hz.2]
  have r0 : rightD m 0 = 1 := by
    apply (slice_right m 0 h0).unique
    apply (hasFDerivAt_id (𝕜 := ℂ) (0 : G.model)).congr_of_eventuallyEq
    filter_upwards [decode_regular G] with z hz
    change encode G 1 (decode G 1 z * decode G 1 0) = z
    rw [decode_zero, mul_one, hz.2]
  have eq : ∀ᶠ z in 𝓝 (0 : G.model), rightD m z * chartRep G z = leftD m z := by
    filter_upwards [near_differentiable m hm] with z hz
    let g := decode G 1 z
    have dr : HasFDerivAt (fun v => m (v,z)) (rightD m z)
        (conjugationInChart (G := G) g 0) := by
      rw [conjugationInChart_zero]
      exact slice_right m z hz.2
    have d := dr.comp (0 : G.model) (differential_conj G g)
    have e : (fun v => m (conjugationInChart (G := G) g v,z)) =ᶠ[𝓝 (0 : G.model)]
        (fun v => m (z,v)) := by
      filter_upwards [(conj_tendsto G g).eventually (decode_encode_near G)] with v hv
      change encode G 1 (decode G 1 (encode G 1 (MulAut.conj g (decode G 1 v))) * g) =
        encode G 1 (g * decode G 1 v)
      rw [hv, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
    exact d.unique ((slice_left m z hz.1).congr_of_eventuallyEq e)
  exact (adjoint_derivative m (chartRep G) hm (chartRep_cd G) (chartRep_zero G)
    l0 r0 eq x y).trans (leftBracket_eq_groupLieAlgebra (G := G) x y)

private theorem representation_holomorphic :
    MDifferentiable 𝓘(ℂ, G.model) 𝓘(ℂ, Op G.model) (representation G) := by
  have h0 : MDifferentiableAt 𝓘(ℂ, G.model) 𝓘(ℂ, Op G.model)
      (chartRep G) (encode G 1 (1 : G.carrier)) := by
    rw [encode_one G]
    exact (chartRep_cd G).contMDiffAt.mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt 𝓘(ℂ, G.model) 𝓘(ℂ, Op G.model) (representation G) 1 := by
    apply (h0.comp 1 (encode_derivative_center G (1 : G.carrier)).mdifferentiableAt).congr_of_eventuallyEq
    filter_upwards [decode_encode_near G] with x hx
    exact congrArg (representation G) hx.symm
  intro g
  have ml : MDifferentiableAt 𝓘(ℂ, G.model) 𝓘(ℂ, G.model) (fun x => g⁻¹ * x) g :=
    (contMDiff_mul_left (I := 𝓘(ℂ, G.model)) (a := g⁻¹) (n := ⊤)).mdifferentiable (by simp) g
  have h2 : MDifferentiableAt 𝓘(ℂ, G.model) 𝓘(ℂ, Op G.model)
      (representation G) (g⁻¹ * g) := by rw [inv_mul_cancel]; exact h1
  let L := ContinuousLinearMap.compL ℂ G.model G.model G.model (representation G g)
  have cl : ContDiff ℂ 1 L := L.contDiff
  have h3 : MDifferentiableAt 𝓘(ℂ, Op G.model) 𝓘(ℂ, Op G.model) L
      (representation G (g⁻¹ * g)) := cl.contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt 𝓘(ℂ, G.model) 𝓘(ℂ, Op G.model)
      (fun x => representation G g * representation G (g⁻¹ * x)) g :=
    h3.comp g (h2.comp g ml)
  have eq : (fun x => representation G g * representation G (g⁻¹ * x)) = representation G := by
    funext x
    rw [← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [eq] at h4
  exact h4

private theorem representation_mfderiv :
    mfderiv 𝓘(ℂ, G.model) 𝓘(ℂ, Op G.model) (representation G) 1 = infinitesimal G := by
  have hd := decode_derivative_zero G (1 : G.carrier)
  have h := mfderiv_comp (0 : G.model)
    (representation_holomorphic G (decode G 1 0)) hd.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hd.mfderiv, decode_zero] at h
  exact h.symm

/-- Differentiating conjugation equivariance proves bracket preservation. -/
private theorem representation_preserves (g : G.carrier) :
    Preserves (infinitesimal G) (representation G g) := by
  let k := conjugationInChart (G := G) g
  have dk : HasFDerivAt k (representation G g) 0 := differential_conj G g
  have da : HasFDerivAt (chartRep G) (infinitesimal G) (k 0) := by
    unfold k
    rw [conjugationInChart_zero]
    exact chartRep_fd G
  intro x y
  have l := (representation G g).hasFDerivAt.comp (0 : G.model)
    ((chartRep_fd G).clm_apply (hasFDerivAt_const y (0 : G.model)))
  have r := (da.comp (0 : G.model) dk).clm_apply
    (hasFDerivAt_const (representation G g y) (0 : G.model))
  have eq : (fun z => chartRep G (k z) (representation G g y)) =ᶠ[𝓝 (0 : G.model)]
      (fun z => representation G g (chartRep G z y)) := by
    filter_upwards [(conj_tendsto G g).eventually (decode_encode_near G)] with z hz
    change (representation G (decode G 1 (encode G 1 (MulAut.conj g (decode G 1 z)))) *
      representation G g) y = (representation G g * representation G (decode G 1 z)) y
    rw [hz, ← map_mul, ← map_mul, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
  have e := congrArg (fun p : Op G.model => p x) ((l.congr_of_eventuallyEq eq).unique r)
  simpa only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, zero_apply, Function.comp_apply,
    map_zero, add_zero, zero_add] using e

private theorem representation_automorphism (g : G.carrier) :
    representation G g ∈ automorphisms (infinitesimal G) := by
  refine ⟨representation_preserves G g, representation G (g⁻¹),
    representation_preserves G (g⁻¹), ?_, ?_⟩
  · rw [← map_mul, mul_inv_cancel, map_one]
  · rw [← map_mul, inv_mul_cancel, map_one]

/-- Apply the trace-pairing argument to the actual Lie algebra of G. -/
private theorem infinitesimal_algebra (ss : SemisimpleAtIdentity G)
    (D : Op G.model) (hD : IsDerivation (infinitesimal G) D) :
    ∃! x, infinitesimal G x = D := by
  letI := smooth_group G
  letI : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ G.model
  letI : LieAlgebra.IsSemisimple ℂ (GroupLieAlgebra 𝓘(ℂ, G.model) G.carrier) := ss
  letI : FiniteDimensional ℂ (GroupLieAlgebra 𝓘(ℂ, G.model) G.carrier) :=
    inferInstanceAs (FiniteDimensional ℂ G.model)
  let d : Module.End ℂ (GroupLieAlgebra 𝓘(ℂ, G.model) G.carrier) := D.toLinearMap
  have hd : ∀ x y, d ⁅x,y⁆ = ⁅d x,y⁆ + ⁅x,d y⁆ := by
    intro x y
    have h := hD x y
    rw [infinitesimal_apply G x y, infinitesimal_apply G (D x) y,
      infinitesimal_apply G x (D y)] at h
    exact h
  obtain ⟨x, hx, hu⟩ := inner_unique (GroupLieAlgebra 𝓘(ℂ, G.model) G.carrier) d hd
  refine ⟨x, ContinuousLinearMap.ext (fun y => (infinitesimal_apply G x y).trans (hx y)), ?_⟩
  intro z hz
  apply hu z
  intro y
  exact (infinitesimal_apply G z y).symm.trans (DFunLike.congr_fun hz y)

private theorem adjoint_local_section (hin : Function.Injective (infinitesimal G))
    (inner : ∀ D, IsDerivation (infinitesimal G) D → ∃! x, infinitesimal G x = D) :
    LocalSection (representation G) (infinitesimal G) := by
  obtain ⟨s, s1, ds, cs, sr, sl⟩ := local_parameter (infinitesimal G) hin inner
    (chartRep G) (chartRep_zero G) (chartRep_cd G) (chartRep_fd G)
    (fun x => representation_preserves G (decode G 1 x))
  have ts : Tendsto s (𝓝 (1 : Op G.model)) (𝓝 0) := by
    simpa only [s1] using ds.continuousAt.tendsto
  have te : Tendsto (encode G 1) (𝓝 (1 : G.carrier)) (𝓝 0) := by
    simpa only [encode_one G] using (encode_regular G).continuousAt.tendsto
  have dd : ContMDiffAt 𝓘(ℂ, G.model) 𝓘(ℂ, G.model) 1 (decode G 1) (s 1) := by
    rw [s1]
    exact (decode_contMDiffAt_zero G (1 : G.carrier)).of_le le_top
  refine ⟨decode G 1 ∘ s, by simp [s1, decode_zero], dd.comp 1 ds.contMDiffAt, ?_, ?_⟩
  · filter_upwards [cs, sr, ts.eventually (decode_regular G)] with T hc hr hd
    exact ⟨hd.1.tendsto.comp hc.tendsto, hr⟩
  · filter_upwards [decode_encode_near G, te.eventually sl] with x hx h
    change s (representation G (decode G 1 (encode G 1 x))) = encode G 1 x at h
    rw [hx] at h
    change decode G 1 (s (representation G x)) = x
    rw [h, hx]

end LieGroupGeometry

/-- The adjoint covering of the identity component of Aut_C(Lie(G)).
The homomorphism F is the differential of conjugation. Its differential B
at one is the intrinsic adjoint Lie algebra map. Its image is exactly the
complex tangent algebra of the automorphism group, equivalently all complex
derivations. The last identity records compatibility with the Lie bracket.
The kernel assertion identifies the kernel pointwise with the group center.
This is the adjoint-covering step in the proof of the compact-form integration
result used for Definition 2.34 in Associated bundles. -/
theorem adjointCovering (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ, G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
    (ss : SemisimpleAtIdentity G) :
    ∃ (F : G.carrier →* Op G.model) (B : G.model →L[ℂ] Op G.model),
      (∀ g, F g = mfderiv 𝓘(ℂ, G.model) 𝓘(ℂ, G.model) (fun h => MulAut.conj g h) 1) ∧
      (∀ x y : GroupLieAlgebra 𝓘(ℂ, G.model) G.carrier,
        B x y = (⁅x,y⁆ : GroupLieAlgebra 𝓘(ℂ, G.model) G.carrier)) ∧
      MDifferentiable 𝓘(ℂ, G.model) 𝓘(ℂ, Op G.model) F ∧
      mfderiv 𝓘(ℂ, G.model) 𝓘(ℂ, Op G.model) F 1 = B ∧
      Set.range F = identityAut B ∧
      (∃ π : G.carrier → ↥(identityAut B), Function.Surjective π ∧ ∀ g, (π g).val = F g) ∧
      CoveringSheets F (identityAut B) ∧
      (∀ g, F g = 1 ↔ g ∈ Subgroup.center G.carrier) ∧
      Function.Injective B ∧
      (∀ D, LieAtOne (identityAut B) D ↔ IsDerivation B D) ∧
      (∀ D, IsDerivation B D ↔ ∃! x, B x = D) ∧
      ∀ x y, B (B x y) = B x * B y - B y * B x := by
  letI := group_topology G
  have hol := representation_holomorphic G
  have mem (x : G.carrier) : representation G x ∈ identityAut (infinitesimal G) :=
    image_in_component (representation G) (infinitesimal G) hol.continuous
      (representation_automorphism G) ⟨x, rfl⟩
  have tangent (x : G.model) :
      LieAtOne (identityAut (infinitesimal G)) (infinitesimal G x) :=
    tangent_of_parameter (infinitesimal G) (chartRep G) (chartRep_zero G)
      (chartRep_cd G) (chartRep_fd G) (fun v => mem (decode G 1 v)) x
  have jac (x : G.model) : IsDerivation (infinitesimal G) (infinitesimal G x) :=
    tangent_is_derivation _ _ (tangent x)
  have inner := infinitesimal_algebra G ss
  have hin : Function.Injective (infinitesimal G) := by
    intro x y h
    exact (inner _ (jac y)).unique h rfl
  have sec := adjoint_local_section G hin inner
  have im := image_component (representation G) (infinitesimal G) hol.continuous
    (representation_automorphism G) sec
  refine ⟨representation G, infinitesimal G, fun _ => rfl, infinitesimal_apply G,
    hol, representation_mfderiv G, im, ?_,
    translated_sheets _ _ hol.continuous im sec, ?_, hin, ?_, ?_, ?_⟩
  · let π : G.carrier → ↥(identityAut (infinitesimal G)) :=
      fun g => ⟨representation G g, mem g⟩
    refine ⟨π, ?_, fun _ => rfl⟩
    intro t
    have ht : t.val ∈ Set.range (representation G) := by rw [im]; exact t.property
    obtain ⟨g, hg⟩ := ht
    exact ⟨g, Subtype.ext hg⟩
  · intro g
    constructor
    · exact kernel_central _ _ sec
    · intro hg
      have eq : (fun x => MulAut.conj g x) = (fun x => MulAut.conj (1 : G.carrier) x) := by
        funext x
        change g * x * g⁻¹ = 1 * x * (1 : G.carrier)⁻¹
        rw [← Subgroup.mem_center_iff.mp hg x, mul_assoc, mul_inv_cancel, mul_one,
          one_mul, inv_one, mul_one]
      have h : representation G g = representation G 1 := by
        change differentialOne G (fun x => MulAut.conj g x) =
          differentialOne G (fun x => MulAut.conj (1 : G.carrier) x)
        exact congrArg (differentialOne G) eq
      exact h.trans (map_one (representation G))
  · intro D
    constructor
    · exact tangent_is_derivation _ _
    · intro h
      obtain ⟨x, hx, _⟩ := inner D h
      rw [← hx]
      exact tangent x
  · intro D
    refine ⟨inner D, ?_⟩
    rintro ⟨x, hx, _⟩
    rw [← hx]
    exact jac x
  · intro x y
    apply ContinuousLinearMap.ext
    intro z
    change infinitesimal G (infinitesimal G x y) z =
      infinitesimal G x (infinitesimal G y z) - infinitesimal G y (infinitesimal G x z)
    exact eq_sub_of_add_eq (jac x y z).symm

end NzLean.Algebra.SemisimpleAdjointCovering

end
