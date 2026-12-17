import ComplexFiberBundle.Algebra.LieAlgebras.DerivedSubgroupLieAlgebra
import ComplexFiberBundle.Algebra.LieGroups.CentralInclusionAndAbelianCover
import Mathlib.Tactic.Linarith

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
proof of Lemma 3.23. The central quotient coordinates give a local
section of the product of inclusions. The semisimple adjoint
representation isolates its central kernel. Both statements are then
transported to the specified covers.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff
open ComplexFiberBundle.Algebra.LieAlgebras

namespace ComplexFiberBundle.Algebra.LieGroups

set_option maxHeartbeats 2700000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem isolatedLevel [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {u : E → F} (hi : Function.Injective (fderiv ℂ u 0)) :
    ∀ᶠ x in 𝓝 (0 : E), u x = u 0 → x = 0 := by
  by_cases hd : DifferentiableAt ℂ u 0
  · let A := fderiv ℂ u 0
    let e := LinearEquiv.ofInjective A.toLinearMap hi
    let B := e.symm.toLinearMap.toContinuousLinearMap
    have hb (x : E) : ‖x‖ ≤ ‖B‖ * ‖A x‖ := by
      have he : B (e x) = x := e.symm_apply_apply x
      have h := B.le_opNorm (e x)
      rw [he] at h
      exact h
    have hp : 0 < ‖B‖ + 1 := by linarith [norm_nonneg B]
    filter_upwards [hd.hasFDerivAt.isLittleO.bound (inv_pos.mpr hp)] with x hx hu
    change ‖u x - u 0 - A (x - 0)‖ ≤ (‖B‖ + 1)⁻¹ * ‖x - 0‖ at hx
    simp only [hu,sub_self,sub_zero,zero_sub,norm_neg] at hx
    have hm := (le_inv_mul_iff₀ hp).mp hx
    have hz : ‖A x‖ = 0 := by linarith only [hm,hb x,norm_nonneg (A x)]
    apply hi
    change A x = A 0
    rw [map_zero]
    exact norm_eq_zero.mp hz
  · rw [fderiv_zero_of_not_differentiableAt hd] at hi
    exact Eventually.of_forall fun _ _ => hi rfl

private theorem centralLieZero {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (hr : LieAlgebra.radical ℂ L = ⊥)
    (x : L) (hx : ∀ y : L, ⁅x,y⁆ = 0) : x = 0 := by
  have hz : x ∈ LieAlgebra.center ℂ L := by
    change ∀ y : L, ⁅y,x⁆ = 0
    intro y
    rw [← lie_skew,hx,neg_zero]
  have hle : LieAlgebra.center ℂ L ≤ LieAlgebra.radical ℂ L := by
    unfold LieAlgebra.radical
    apply le_sSup
    simp only [Set.mem_setOf_eq]
    infer_instance
  rw [hr] at hle
  exact hle hz

/-- An element near the identity of a semisimple group which commutes
with the entire group has zero identity coordinate. -/
private theorem noSmallCentral [FiniteDimensional ℂ E]
    {S : Type*} [Group S] [TopologicalSpace S]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (d : IdentityChart S E) (i : L ≃ₗ[ℂ] E)
    (hd : d.Models i) (hr : LieAlgebra.radical ℂ L = ⊥) :
    ∀ᶠ x in 𝓝 (1 : S), (∀ y : S, y * x = x * y) → x = 1 := by
  let A : E → (E →L[ℂ] E) := fun v => d.adjoint (d.pt v)
  have hi : Function.Injective (fderiv ℂ A 0) := by
    have ker (v : E) (hv : fderiv ℂ A 0 v = 0) : v = 0 := by
      obtain ⟨x,rfl⟩ := i.surjective v
      have hx : x = 0 := by
        apply centralLieZero hr
        intro y
        apply i.injective
        rw [hd x y,map_zero]
        exact congrArg (fun T : E →L[ℂ] E => T (i y)) hv
      rw [hx,map_zero]
    intro v w h
    exact sub_eq_zero.mp (ker (v-w) (by rw [map_sub,h,sub_self]))
  filter_upwards [d.pt_read,d.toZero.eventually (isolatedLevel hi)] with x hx h hcomm
  have hc : d.conjugate x = d.conjugate (1 : S) := by
    funext y
    change d.read (x * d.pt y * x⁻¹) = d.read (1 * d.pt y * (1 : S)⁻¹)
    rw [← hcomm (d.pt y),mul_assoc,mul_inv_cancel,mul_one,one_mul,inv_one,mul_one]
  have he : A (d.read x) = A 0 := by
    change d.adjoint (d.pt (d.read x)) = d.adjoint (d.pt 0)
    rw [hx,d.pt_zero]
    exact congrArg (fun f : E → E => fderiv ℂ f 0) hc
  have hz := h he
  rw [← hx,hz,d.pt_zero]

variable {G S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group S] [TopologicalSpace S]

private theorem torusInCenter (r : ℕ) (Z : Subgroup G)
    (hZ : (Z : Set G) = connectedComponentIn (Subgroup.center G : Set G) (1 : G))
    (q : (TorusSpace r)ˣ × S →* G) (hq : Function.Surjective q)
    (t : TorusSpace r → (TorusSpace r)ˣ)
    (ht : ∀ x : TorusSpace r, (t x : TorusSpace r) = NormedSpace.exp x)
    (ht0 : t 0 = 1)
    (tu : Tendsto (fun x => q (t x,1)) (𝓝 0) (𝓝 1)) :
    ∀ x : TorusSpace r, q (t x,1) ∈ Z := by
  let u : TorusSpace r → G := fun x => q (t x,1)
  have u0 : u 0 = 1 := by
    change q (t 0,1) = 1
    rw [ht0]
    exact map_one q
  have uadd (x y : TorusSpace r) : u (x+y) = u x * u y := by
    have he : t (x+y) = t x * t y := by
      apply Units.ext
      change (t (x+y) : TorusSpace r) = (t x : TorusSpace r) * (t y : TorusSpace r)
      rw [ht,ht,ht]
      exact NormedSpace.exp_add_of_commute (show Commute x y from mul_comm _ _)
    dsimp only [u]
    rw [he,← map_mul,Prod.mk_mul_mk,one_mul]
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ts : Tendsto (fun y : TorusSpace r => y - x) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self] using
        (show Continuous (fun y : TorusSpace r => y - x) from
          continuous_id.sub continuous_const).tendsto x
    have htend : Tendsto u (𝓝 0) (𝓝 1) := tu
    have h := (htend.comp ts).mul
      (tendsto_const_nhds : Tendsto (fun _ : TorusSpace r => u x) (𝓝 x) (𝓝 (u x)))
    change Tendsto (fun y => u (y - x) * u x) (𝓝 x) (𝓝 (1 * u x)) at h
    change Tendsto u (𝓝 x) (𝓝 (u x))
    simpa only [← uadd,sub_add_cancel,one_mul] using h
  have hcenter : Set.range u ⊆ (Subgroup.center G : Set G) := by
    rintro _ ⟨x,rfl⟩
    change u x ∈ Subgroup.center G
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨⟨a,s⟩,rfl⟩ := hq y
    dsimp only [u]
    rw [← map_mul,← map_mul]
    simp only [Prod.mk_mul_mk,mul_one,one_mul,mul_comm a (t x)]
  have hconn : IsPreconnected (Set.range u) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image u hu.continuousOn
  have hone : (1 : G) ∈ Set.range u := ⟨0,u0⟩
  have hsub : Set.range u ⊆ connectedComponentIn (Subgroup.center G : Set G) 1 := by
    apply hconn.subset_connectedComponentIn <;> assumption
  intro x
  change u x ∈ (Z : Set G)
  rw [hZ]
  exact hsub ⟨x,rfl⟩

/-- In the quotient coordinates the two factors give the two coordinate
axes. This supplies a section on a neighborhood of the identity. -/
private theorem productSection (r : ℕ) (Z D : Subgroup G)
    (hZ : (Z : Set G) = connectedComponentIn (Subgroup.center G : Set G) (1 : G))
    (c : IdentityChart S E) (q : (TorusSpace r)ˣ × S →* G)
    (hq : Function.Surjective q) (t : TorusSpace r → (TorusSpace r)ˣ)
    (g : IdentityChart G (TorusSpace r × E)) (d : IdentityChart D E)
    (ht : ∀ x : TorusSpace r, (t x : TorusSpace r) = NormedSpace.exp x)
    (hg : ∀ x : TorusSpace r × E, g.pt x = q (t x.1,c.pt x.2))
    (hd : ∀ᶠ v in 𝓝 (0 : E), g.read (D.subtype (d.pt v)) = (0,v)) :
    ∃ s : G → Z × D, Tendsto s (𝓝 1) (𝓝 1) ∧
      ∀ᶠ x in 𝓝 (1 : G), ((s x).1 : G) * ((s x).2 : G) = x := by
  have ht0 : t 0 = 1 := by
    apply Units.ext
    change (t 0 : TorusSpace r) = 1
    rw [ht,NormedSpace.exp_zero]
  have th : Tendsto (fun x : TorusSpace r => (x,(0 : E))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have tu : Tendsto (fun x => q (t x,1)) (𝓝 0) (𝓝 1) := by
    simpa only [Function.comp_def,hg,c.pt_zero] using g.toOne.comp th
  have hz := torusInCenter r Z hZ q hq t ht ht0 tu
  let z : TorusSpace r → Z := fun x => ⟨q (t x,1),hz x⟩
  have tz : Tendsto z (𝓝 0) (𝓝 1) := by
    rw [tendsto_subtype_rng]
    exact tu
  have td : Tendsto (fun v => D.subtype (d.pt v)) (𝓝 0) (𝓝 1) :=
    (continuous_subtype_val.tendsto (1 : D)).comp d.toOne
  have haxis : ∀ᶠ v in 𝓝 (0 : E), (d.pt v : G) = q (1,c.pt v) := by
    filter_upwards [td.eventually g.pt_read,hd] with v hv hr
    rw [hr,hg] at hv
    change q (t 0,c.pt v) = (d.pt v : G) at hv
    rw [ht0] at hv
    exact hv.symm
  have t₁ : Tendsto (fun x => (g.read x).1) (𝓝 1) (𝓝 0) :=
    (continuous_fst.tendsto (0 : TorusSpace r × E)).comp g.toZero
  have t₂ : Tendsto (fun x => (g.read x).2) (𝓝 1) (𝓝 0) :=
    (continuous_snd.tendsto (0 : TorusSpace r × E)).comp g.toZero
  let s : G → Z × D := fun x => (z (g.read x).1,d.pt (g.read x).2)
  refine ⟨s,(tz.comp t₁).prodMk_nhds (d.toOne.comp t₂),?_⟩
  filter_upwards [g.pt_read,t₂.eventually haxis] with x hx hv
  change q (t (g.read x).1,1) * (d.pt (g.read x).2 : G) = x
  rw [hv,← map_mul,Prod.mk_mul_mk,mul_one,one_mul]
  exact (hg (g.read x)).symm.trans hx

private theorem coverAtOne {U H : Type*}
    [Group U] [TopologicalSpace U] [Group H] [TopologicalSpace H]
    (p : U →* H) (hp : IsCoveringMap p) :
    ∃ b : H → U, Tendsto b (𝓝 1) (𝓝 1) ∧
      (∀ᶠ y in 𝓝 1, p (b y) = y) ∧
      ∀ᶠ x in 𝓝 1, p x = 1 → x = 1 := by
  obtain ⟨e,hs,he⟩ := hp.isLocalHomeomorph (1 : U)
  have eq (x : U) (hx : x ∈ e.source) : p x = e x := by
    first
    | exact congrFun he x
    | exact (congrFun he x).symm
    | exact he hx
    | exact (he hx).symm
  have h1 : e 1 = 1 := (eq 1 hs).symm.trans (map_one p)
  have ht : (1 : H) ∈ e.target := by simpa only [h1] using e.map_source hs
  have hi : e.symm 1 = 1 := by simpa only [h1] using e.left_inv hs
  refine ⟨e.symm,?_,?_,?_⟩
  · simpa only [hi] using (e.symm.continuousAt ht).tendsto
  · filter_upwards [e.open_target.mem_nhds ht] with y hy
    exact (eq _ (e.symm.map_source hy)).trans (e.right_inv hy)
  · filter_upwards [e.open_source.mem_nhds hs] with x hx h
    have heq : e x = 1 := (eq x hx).symm.trans h
    exact (e.left_inv hx).symm.trans ((congrArg e.symm heq).trans hi)

/-- The product of the lifted inclusions is a genuine homomorphism with
a two-sided inverse germ. The semisimple factor is the subgroup carrying
the indicated derived-axis chart. -/
theorem liftedProductLocalInverse [FiniteDimensional ℂ E]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (r : ℕ) (Z D : Subgroup G)
    (hZ : (Z : Set G) = connectedComponentIn (Subgroup.center G : Set G) (1 : G))
    (c : IdentityChart S E) (i : L ≃ₗ[ℂ] E)
    (hr : LieAlgebra.radical ℂ L = ⊥)
    (q : (TorusSpace r)ˣ × S →* G) (hq : Function.Surjective q)
    (t : TorusSpace r → (TorusSpace r)ˣ)
    (g : IdentityChart G (TorusSpace r × E)) (d : IdentityChart D E)
    (ht : ∀ x : TorusSpace r, (t x : TorusSpace r) = NormedSpace.exp x)
    (hg : ∀ x : TorusSpace r × E, g.pt x = q (t x.1,c.pt x.2))
    (hd : ∀ᶠ v in 𝓝 (0 : E), g.read (D.subtype (d.pt v)) = (0,v))
    (hi : d.Models i)
    {U V : Type*} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    (qZ : U →* Z) (qD : V →* D)
    (pZ : IsCoveringMap qZ) (pD : IsCoveringMap qD) :
    ∃ f : (U × V) →* G,
      (∀ p : U × V, f p = (qZ p.1 : G) * (qD p.2 : G)) ∧
      ∃ b : G → U × V, Tendsto b (𝓝 1) (𝓝 1) ∧
        (∀ᶠ p in 𝓝 1, b (f p) = p) ∧ ∀ᶠ x in 𝓝 1, f (b x) = x := by
  have hzc : Z ≤ Subgroup.center G := by
    change (Z : Set G) ⊆ (Subgroup.center G : Set G)
    rw [hZ]
    apply connectedComponentIn_subset
  let a := Z.subtype.comp qZ
  let b := D.subtype.comp qD
  have comm (x : U) (y : G) : y * a x = a x * y :=
    Subgroup.mem_center_iff.mp (hzc (qZ x).property) y
  let f : (U × V) →* G := {
    toFun := fun p => a p.1 * b p.2
    map_one' := by
      change a 1 * b 1 = 1
      rw [map_one,map_one,one_mul]
    map_mul' := by
      intro x y
      change a (x.1 * y.1) * b (x.2 * y.2) = a x.1 * b x.2 * (a y.1 * b y.2)
      rw [map_mul,map_mul,mul_assoc,← mul_assoc (a y.1) (b x.2) (b y.2),
        ← comm y.1 (b x.2),mul_assoc (b x.2) (a y.1) (b y.2),
        mul_assoc (a x.1) (b x.2)] }
  have ca : Continuous a := continuous_subtype_val.comp pZ.continuous
  have cb : Continuous b := continuous_subtype_val.comp pD.continuous
  have cf : Continuous f := (ca.comp continuous_fst).mul (cb.comp continuous_snd)
  have tf : Tendsto f (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using cf.tendsto (1 : U × V)
  obtain ⟨l,tl,hl,kl⟩ := coverAtOne qZ pZ
  obtain ⟨m,tm,hm,km⟩ := coverAtOne qD pD
  have tx : Tendsto (@Prod.fst U V) (𝓝 1) (𝓝 1) := continuous_fst.tendsto _
  have ty : Tendsto (@Prod.snd U V) (𝓝 1) (𝓝 1) := continuous_snd.tendsto _
  have td : Tendsto qD (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using pD.continuous.tendsto (1 : V)
  have tsd : Tendsto (fun p : U × V => qD p.2) (𝓝 1) (𝓝 1) := td.comp ty
  have hk : ∀ᶠ p in 𝓝 (1 : U × V), f p = 1 → p = 1 := by
    filter_upwards [tx.eventually kl,ty.eventually km,
      tsd.eventually (noSmallCentral d i hi hr)] with p h₁ h₂ h₃ he
    change a p.1 * b p.2 = 1 at he
    have hb : b p.2 = (a p.1)⁻¹ := by
      calc
        b p.2 = (a p.1)⁻¹ * (a p.1 * b p.2) := (inv_mul_cancel_left _ _).symm
        _ = (a p.1)⁻¹ := by rw [he,mul_one]
    have hc : b p.2 ∈ Subgroup.center G := by
      rw [hb]
      exact (Subgroup.center G).inv_mem (hzc (qZ p.1).property)
    have hv : qD p.2 = 1 := h₃ fun y =>
      Subtype.ext (Subgroup.mem_center_iff.mp hc (y : G))
    have hb' : b p.2 = 1 := congrArg (fun y : D => (y : G)) hv
    rw [hb',mul_one] at he
    exact Prod.ext (h₁ (Subtype.ext he)) (h₂ hv)
  obtain ⟨s,ts,hs⟩ := productSection r Z D hZ c q hq t g d ht hg hd
  have t₁ : Tendsto (fun x => (s x).1) (𝓝 1) (𝓝 1) :=
    (continuous_fst.tendsto (1 : Z × D)).comp ts
  have t₂ : Tendsto (fun x => (s x).2) (𝓝 1) (𝓝 1) :=
    (continuous_snd.tendsto (1 : Z × D)).comp ts
  let v : G → U × V := fun x => (l (s x).1,m (s x).2)
  have tv : Tendsto v (𝓝 1) (𝓝 1) := (tl.comp t₁).prodMk_nhds (tm.comp t₂)
  have fv : ∀ᶠ x in 𝓝 (1 : G), f (v x) = x := by
    filter_upwards [t₁.eventually hl,t₂.eventually hm,hs] with x h₁ h₂ h₃
    change (qZ (l (s x).1) : G) * (qD (m (s x).2) : G) = x
    rw [h₁,h₂]
    exact h₃
  refine ⟨f,fun _ => rfl,v,tv,?_,fv⟩
  have tinv : Tendsto (fun p : U × V => p⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using continuous_inv.tendsto (1 : U × V)
  have tt : Tendsto (fun p : U × V => v (f p) * p⁻¹) (𝓝 1) (𝓝 1) :=
    MatrixLie.mulOne (tv.comp tf) tinv
  filter_upwards [tf.eventually fv,tt.eventually hk] with p h k
  apply mul_inv_eq_one.mp
  apply k
  rw [map_mul,h,map_inv,mul_inv_cancel]

end ComplexFiberBundle.Algebra.LieGroups

end