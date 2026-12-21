import NonlinearBKNMorphism.Geometry.HolomorphicConnections.InducedPureConnection
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.FunProp

/-!
Li–Sheng, arXiv:2602.13838v3, §2, Proposition 2.6,
prop:dbar_complex_structure.

We use the smooth fiber bundle, relative complex structure, adapted charts,
complexified real tangents and vertical quotient of Lemma 2.14. The operator
itself takes values in the quotient. No global lifting is part of its data.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter
open NzLean.DifferentialGeometry.Bundle214

namespace NzLean.Foundations.Proposition26

section ComplexLinearAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma real_scale (a : ℂ) (z : CVec E) :
    vr (a • z) = a.re • vr z - a.im • vi z := by
  rfl

private lemma imag_scale (a : ℂ) (z : CVec E) :
    vi (a • z) = a.im • vr z + a.re • vi z := by
  exact add_comm _ _

private lemma bar_scalar (a : ℂ) (z : CVec E) :
    barV (a • z) = (⟨a.re, -a.im⟩ : ℂ) • barV z := by
  apply vec_ext
  · rw [vr_barV, real_scale, real_scale, vr_barV, vi_barV]
    change a.re • vr z - a.im • vi z = a.re • vr z - (-a.im) • (-vi z)
    rw [neg_smul, smul_neg, neg_neg]
  · rw [vi_barV, imag_scale, imag_scale, vr_barV, vi_barV]
    change -(a.im • vr z + a.re • vi z) = (-a.im) • vr z + a.re • (-vi z)
    rw [neg_smul, smul_neg]
    abel

/-- Conjugation of a complex subspace of a complexified real space. -/
def reflected (L : Submodule ℂ (CVec E)) : Submodule ℂ (CVec E) where
  carrier := {z | barV z ∈ L}
  zero_mem' := by
    change barV (0 : CVec E) ∈ L
    have h : barV (0 : CVec E) = 0 := by apply vec_ext <;> simp
    rw [h]
    exact L.zero_mem
  add_mem' := by
    intro z w hz hw
    change barV (z + w) ∈ L
    have h : barV (z + w) = barV z + barV w := by
      apply vec_ext
      · rfl
      · simp only [vi_barV, vi_add]
        abel
    rw [h]
    exact L.add_mem hz hw
  smul_mem' := by
    intro a z hz
    change barV (a • z) ∈ L
    rw [bar_scalar]
    exact L.smul_mem _ hz

private lemma turn {L : Submodule ℂ (CVec E)} {z : CVec E} (hz : z ∈ L) :
    barV z ∈ reflected L := by
  change barV (barV z) ∈ L
  rw [barV_barV]
  exact hz

private lemma reflected_twice (L : Submodule ℂ (CVec E)) :
    reflected (reflected L) = L := by
  apply SetLike.ext
  intro z
  change barV (barV z) ∈ L ↔ z ∈ L
  rw [barV_barV]

/-- The real projection on either summand of a conjugate decomposition
is onto, by decomposing the real vector (a,0). -/
private lemma real_surj {L : Submodule ℂ (CVec E)}
    (h : IsCompl L (reflected L)) (a : E) :
    ∃ z : CVec E, z ∈ reflected L ∧ vr z = a := by
  have hm : vec a (0 : E) ∈ L ⊔ reflected L := by
    simp [h.sup_eq_top]
  obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp hm
  exact ⟨barV v + w, (reflected L).add_mem (turn hv) hw, congrArg vr he⟩

private lemma real_inj {L : Submodule ℂ (CVec E)}
    (h : IsCompl L (reflected L)) {z w : CVec E}
    (hz : z ∈ reflected L) (hw : w ∈ reflected L) (he : vr z = vr w) : z = w := by
  have h0 : vr (z - w) = 0 := by rw [vr_sub, he, sub_self]
  have hneg : barV (z - w) = -(z - w) := by
    apply vec_ext
    · rw [vr_barV, vr_neg, h0, neg_zero]
    · rfl
  have hm := (reflected L).sub_mem hz hw
  have hb : barV (z - w) ∈ L := hm
  rw [hneg] at hb
  have hl := L.neg_mem hb
  rw [neg_neg] at hl
  have hi : z - w ∈ L ⊓ reflected L := ⟨hl, hm⟩
  rw [h.inf_eq_bot] at hi
  apply sub_eq_zero.mp
  simpa using hi

/-- A plane with bijective real projection is complementary to its
conjugate. The explicit sum calculation also avoids a dimension argument. -/
private lemma complementary (H : Submodule ℂ (CVec E))
    (onto : ∀ a : E, ∃ z : CVec E, z ∈ H ∧ vr z = a)
    (zero : ∀ z : CVec E, z ∈ H → vr z = 0 → z = 0) :
    IsCompl (reflected H) H := by
  have imaginary (z : CVec E) (hz : z ∈ reflected H) (hw : z ∈ H) : vi z = 0 := by
    have hb : barV z ∈ H := hz
    have h0 : vr (z - barV z) = 0 := by rw [vr_sub, vr_barV, sub_self]
    have h2 := congrArg vi (zero _ (H.sub_mem hw hb) h0)
    rw [vi_sub, vi_barV, sub_neg_eq_add, vi_zero] at h2
    calc
      vi z = (2 : ℝ)⁻¹ • ((2 : ℝ) • vi z) := by
        rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
      _ = 0 := by rw [two_smul, h2, smul_zero]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply bot_unique
    intro z hz
    have hi := imaginary (Complex.I • z)
      ((reflected H).smul_mem Complex.I hz.1) (H.smul_mem Complex.I hz.2)
    rw [imag_scale, Complex.I_im, Complex.I_re, one_smul, zero_smul, add_zero] at hi
    simpa only [zero z hz.2 hi] using (⊥ : Submodule ℂ (CVec E)).zero_mem
  · let S := reflected H ⊔ H
    have real_mem (a : E) : vec a 0 ∈ S := by
      obtain ⟨z, hz, ha⟩ := onto a
      have hb : barV z ∈ S := (le_sup_left : reflected H ≤ S) (turn hz)
      have hw : z ∈ S := (le_sup_right : H ≤ S) hz
      have he : (2 : ℂ) • vec a (0 : E) = z + barV z := by
        rw [two_smul]
        apply vec_ext <;>
          simp only [vr_add, vi_add, vr_vec, vi_vec, vr_barV, vi_barV, ha,
            add_neg_cancel, zero_add]
      have hm : (2 : ℂ) • vec a (0 : E) ∈ S := by
        rw [he]
        exact S.add_mem hw hb
      have hs := S.smul_mem ((2 : ℂ)⁻¹) hm
      rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at hs
      exact hs
    apply top_unique
    intro z _
    have he : vec (vr z) 0 + Complex.I • vec (vi z) 0 = z := by
      apply vec_ext <;>
        simp only [vr_add, vi_add, real_scale, imag_scale, vr_vec, vi_vec,
          Complex.I_re, Complex.I_im, zero_smul, one_smul, sub_zero, add_zero, zero_add]
    have hm := S.add_mem (real_mem (vr z)) (S.smul_mem Complex.I (real_mem (vi z)))
    rw [he] at hm
    exact hm

end ComplexLinearAlgebra

/-- The antiholomorphic tangent of the base inside its complexification.
The pair (b,ib) represents (b + i(ib))/2 in the convention of Lemma 2.14. -/
def Base01 (B : Type*) [AddCommGroup B] [Module ℝ B] [Module ℂ B]
    [IsScalarTower ℝ ℂ B] : Submodule ℂ (CVec B) where
  carrier := {u | vi u = Complex.I • vr u}
  zero_mem' := by
    change vi (0 : CVec B) = Complex.I • vr (0 : CVec B)
    rw [vi_zero, vr_zero, smul_zero]
  add_mem' := by
    intro u v hu hv
    change vi u = Complex.I • vr u at hu
    change vi v = Complex.I • vr v at hv
    change vi (u + v) = Complex.I • vr (u + v)
    rw [vi_add, vr_add, hu, hv, smul_add]
  smul_mem' := by
    intro a u hu
    change vi u = Complex.I • vr u at hu
    change vi (a • u) = Complex.I • vr (a • u)
    have commute (r : ℝ) (b : B) : Complex.I • (r • b) = r • (Complex.I • b) := by
      have cast (w : B) : r • w = (r • (1 : ℂ)) • w := by
        rw [smul_assoc, one_smul]
      rw [cast b, cast (Complex.I • b)]
      exact smul_comm _ _ _
    rw [imag_scale, real_scale, hu, smul_sub, commute, commute,
      smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul,
      smul_neg, sub_neg_eq_add]
    exact add_comm _ _

universe v

variable {B V : Type v}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S}
  (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)

private lemma base_real_inj {u w : CVec B} (hu : u ∈ Base01 B)
    (hw : w ∈ Base01 B) (h : vr u = vr w) : u = w := by
  change vi u = Complex.I • vr u at hu
  change vi w = Complex.I • vr w at hw
  apply vec_ext h
  rw [hu, hw, h]

abbrev Planes (_G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f) :=
  (x : X) → Submodule ℂ (CVec (RealT B V x))

abbrev QuotientAt (x : X) := CVec (RealT B V x) ⧸ vertical01 G x

abbrev OperatorMaps := (x : X) → Base01 B →ₗ[ℂ] QuotientAt G x

section ChartDifferentials

omit [IsScalarTower ℝ ℂ B]

/-- The complexified manifold differential of f. -/
def differential (x : X) : CVec (RealT B V x) →ₗ[ℂ] CVec B where
  toFun z := vec (proj G x (vr z)) (proj G x (vi z))
  map_add' z w := by
    apply vec_ext <;> simp only [vr_vec, vi_vec, vr_add, vi_add, map_add]
  map_smul' a z := by
    change vec (proj G x (vr (a • z))) (proj G x (vi (a • z))) =
      a • vec (proj G x (vr z)) (proj G x (vi z))
    apply vec_ext <;>
      simp only [vr_vec, vi_vec, real_scale, imag_scale, map_sub, map_add, map_smul]

private lemma differential_bar (x : X) (z : CVec (RealT B V x)) :
    differential G x (barV z) = barV (differential G x z) := by
  apply vec_ext
  · rfl
  · change proj G x (-vi z) = -(proj G x (vi z))
    rw [map_neg]

/-- The relative antiholomorphic tangent is the graph of the given J. -/
private lemma vertical_membership (x : X) (z : CVec (RealT B V x)) :
    z ∈ vertical01 G x ↔ ∃ k : (proj G x).ker, z = vec k.val (G.J x k).val := by
  constructor
  · intro hz
    exact hz
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- The map q in the quotient exact sequence. Its composite with mkQ is Df^C. -/
def quotientDifferential (x : X) : QuotientAt G x →ₗ[ℂ] CVec B :=
  (vertical01 G x).liftQ (differential G x) (by
    intro z hz
    obtain ⟨k, rfl⟩ := (vertical_membership G x z).mp hz
    change differential G x (vec k.val (G.J x k).val) = 0
    exact vec_ext k.property (G.J x k).property)

private lemma quotient_zero (x : X) (z : CVec (RealT B V x)) :
    (vertical01 G x).mkQ z = 0 ↔ z ∈ vertical01 G x := by
  change z ∈ LinearMap.ker ((vertical01 G x).mkQ) ↔ _
  rw [Submodule.ker_mkQ]

private lemma same_class (x : X) (z w : CVec (RealT B V x)) :
    (vertical01 G x).mkQ z = (vertical01 G x).mkQ w ↔ z - w ∈ vertical01 G x := by
  rw [← sub_eq_zero, ← map_sub, quotient_zero]

omit [NormedSpace ℂ B] [NormedSpace ℂ V] in
/-- Differentiate a local identity through a smooth parametrization. -/
private lemma local_chain
    {P R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace P M]
    [TopologicalSpace N] [ChartedSpace R N]
    {t : M} {x : X} {i : M → X} {p : X → N} {r : M → N}
    (hx : i t = x)
    (hi : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, B × V) i t)
    (hp : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, R) p x)
    (he : p ∘ i =ᶠ[𝓝 t] r) (a : P) :
    mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, R) p x
      (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, B × V) i t a) =
        mfderiv 𝓘(ℝ, P) 𝓘(ℝ, R) r t a := by
  have hp' : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, R) p (i t) := by
    rw [hx]
    exact hp
  have hd : mfderiv 𝓘(ℝ, P) 𝓘(ℝ, R) (p ∘ i) t =
      mfderiv 𝓘(ℝ, P) 𝓘(ℝ, R) r t := by
    apply Filter.EventuallyEq.mfderiv_eq
    exact he
  have hc := mfderiv_comp t hp' hi
  let w : B × V := mfderiv 𝓘(ℝ, P) 𝓘(ℝ, B × V) i t a
  have hw : mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, R) p (i t) w =
      mfderiv 𝓘(ℝ, P) 𝓘(ℝ, R) r t a :=
    DFunLike.congr_fun (hc.symm.trans hd) a
  rw [hx] at hw
  exact hw

omit [NormedSpace ℂ B] in
/-- At its own center, a preferred chart has the identity as its local
coordinate expression. This uses the chart inverse law on its open target. -/
private lemma center_chart (s : S) :
    MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B) (chartAt B s) s := by
  let b := chartAt B s
  have hs : s ∈ b.source := mem_chart_source B s
  rw [mdifferentiableAt_iff]
  refine ⟨b.continuousAt hs, ?_⟩
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℝ (fun w : B => b (b.symm w)) (b s)
  have hi : DifferentiableAt ℝ (id : B → B) (b s) := differentiableAt_id
  apply hi.congr_of_eventuallyEq
  filter_upwards [b.open_target.mem_nhds (b.map_source hs)] with w hw
  exact b.right_inv hw

/-- Fixing the fiber coordinate of a smooth local trivialization gives a
local section through x. Its derivative is a right inverse of Df at x. -/
private lemma projection_onto (x : X) :
    Function.Surjective (proj G x) := by
  obtain ⟨U, e, hxU, ht⟩ := G.trivializations (f x)
  obtain ⟨hU, hsource, htarget, hover, _, hback⟩ := ht
  have hxe : x ∈ e.source := by rw [hsource]; exact hxU
  let y := (e x).2
  let b := chartAt B (f x)
  let d := chartAt V y
  have hb : f x ∈ b.source := mem_chart_source B (f x)
  have hy : y ∈ d.source := mem_chart_source V y
  let a : S → B × V := fun s => (b s, d y)
  let j : B × V → X := fun w => e.symm (b.symm w.1, d.symm w.2)
  let g : S → X := j ∘ a
  let W : Set (B × V) := {w | w.1 ∈ b.target ∧ w.2 ∈ d.target ∧
    (b.symm w.1, d.symm w.2) ∈ e.target}
  have hj : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ j W := hback (f x) y
  have hm : Set.MapsTo a (U ∩ b.source) W := by
    intro s hs
    refine ⟨b.map_source hs.2, d.map_source hy, ?_⟩
    change (b.symm (b s), d.symm (d y)) ∈ e.target
    rw [b.left_inv hs.2, d.left_inv hy, htarget]
    exact ⟨hs.1, Set.mem_univ _⟩
  have ha : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B × V) a (f x) := by
    have hc : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B) b (f x) :=
      center_chart (B := B) (f x)
    have hpair : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B × V)
        (fun w : B => (w, d y)) (b (f x)) := by
      rw [mdifferentiableAt_iff_differentiableAt]
      fun_prop
    exact hpair.comp (f x) hc
  have hmem : f x ∈ U ∩ b.source := ⟨hxU, hb⟩
  have hn := (hU.inter b.open_source).mem_nhds hmem
  have hg : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B × V) g (f x) := by
    have hd := (hj (a (f x)) (hm hmem)).mdifferentiableWithinAt (by simp)
    exact (hd.comp (f x) ha.mdifferentiableWithinAt hm).mdifferentiableAt hn
  have ge (s : S) (hs : s ∈ b.source) : g s = e.symm (s, y) := by
    change e.symm (b.symm (b s), d.symm (d y)) = _
    rw [b.left_inv hs, d.left_inv hy]
  have gx : g (f x) = x := by
    have eq : (f x, y) = e x := Prod.ext (hover x hxe).symm rfl
    rw [ge _ hb, eq, e.left_inv hxe]
  have hfg : f ∘ g =ᶠ[𝓝 (f x)] (id : S → S) := by
    filter_upwards [hn] with s hs
    have hsy : (s, y) ∈ e.target := by
      rw [htarget]
      exact ⟨hs.1, Set.mem_univ _⟩
    have hh := hover _ (e.map_target hsy)
    rw [e.right_inv hsy] at hh
    change f (g s) = s
    rw [ge s hs.2]
    exact hh.symm
  intro u
  have h := local_chain (B := B) (V := V) gx hg
    ((G.smooth x).mdifferentiableAt (by simp)) hfg u
  rw [mfderiv_id] at h
  exact ⟨mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B × V) g (f x) u, h⟩

/-- Varying only the second coordinate in an adapted chart gives every
vertical coordinate direction. This permits evaluating a quotient
coefficient at zero vertical real coordinate. -/
private lemma vertical_direction (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (v : V) : ∃ k : (proj G x).ker, fiberD c.total x k.val = v := by
  let t := (c.total x).2
  let i : V → B × V := fun s => ((c.total x).1, s)
  let g : V → X := c.total.symm ∘ i
  have gx : g t = x := c.total.left_inv hx
  have ht : i t ∈ c.total.target := c.total.map_source hx
  have hi : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, B × V) i t := by
    rw [mdifferentiableAt_iff_differentiableAt]
    unfold i
    fun_prop
  have hg : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, B × V) g t := by
    have h := (c.total_inverse (i t) ht).mdifferentiableWithinAt (by simp)
    exact (h.mdifferentiableAt (c.total.open_target.mem_nhds ht)).comp t hi
  have hn : ∀ᶠ s in 𝓝 t, i s ∈ c.total.target :=
    hi.continuousAt.eventually (c.total.open_target.mem_nhds ht)
  have hb : f ∘ g =ᶠ[𝓝 t] (fun _ : V => f x) := by
    filter_upwards [hn] with s hs
    have hsrc : g s ∈ c.total.source := c.total.map_target hs
    have he : c.total (g s) = i s := c.total.right_inv hs
    change f (g s) = f x
    apply c.base.injOn (c.lies_over _ hsrc) (c.lies_over _ hx)
    rw [← c.projection _ hsrc, ← c.projection _ hx, he]
  have hv : (fun y : X => (c.total y).2) ∘ g =ᶠ[𝓝 t] (id : V → V) := by
    filter_upwards [hn] with s hs
    exact congrArg Prod.snd (c.total.right_inv hs)
  have hp : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, V)
      (fun y : X => (c.total y).2) x := by
    have hs : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, V)
        (fun w : B × V => w.2) (c.total x) := by
      rw [mdifferentiableAt_iff_differentiableAt]
      fun_prop
    have hc := (c.total_smooth x hx).mdifferentiableWithinAt (by simp)
    exact hs.comp x (hc.mdifferentiableAt (c.total.open_source.mem_nhds hx))
  have hu := local_chain (B := B) (V := V) gx hg
    ((G.smooth x).mdifferentiableAt (by simp)) hb v
  have hw := local_chain (B := B) (V := V) gx hg hp hv v
  rw [mfderiv_const] at hu
  rw [mfderiv_id] at hw
  exact ⟨⟨mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B × V) g t v, hu⟩, hw⟩

end ChartDifferentials

/-- A complementary complex plane is a graph over its real projection.
In adapted coordinates the real input is (b,v). The projection condition
fixes the horizontal imaginary coordinate. We express the vertical graph
coefficient as i v plus the vertical imaginary coordinate, an invertible
change of coordinates in the usual smooth graph condition. -/
def SmoothPlanes (T : Planes G) : Prop :=
  ∀ c : Coord G, ∃ K : (B × V) × (B × V) → V,
    ContDiffOn ℝ ∞ K {w | w.1 ∈ c.total.target} ∧
    ∀ (x : X), x ∈ c.total.source → ∀ z ∈ T x,
      Complex.I • fiberD c.total x (vr z) + fiberD c.total x (vi z) =
        K (c.total x, baseD c.base (f x) (proj G x (vr z)), fiberD c.total x (vr z))

/-- The vertical quotient coordinate of a representative with vertical
components (v,t) is i v - t. This equals twice i times its (1,0)
coordinate and annihilates the relative antiholomorphic graph (v,iv).
The splitting identity prescribes both base components. -/
def SmoothOperator (d : OperatorMaps G) : Prop :=
  ∀ c : Coord G, ∃ L : (B × V) × B → V,
    ContDiffOn ℝ ∞ L {w | w.1 ∈ c.total.target} ∧
    ∀ (x : X), x ∈ c.total.source → ∀ (u : Base01 B) (z : CVec (RealT B V x)),
      d x u = (vertical01 G x).mkQ z →
      Complex.I • fiberD c.total x (vr z) - fiberD c.total x (vi z) =
        L (c.total x, baseD c.base (f x) (vr u.val))

def ProjectsHolomorphically (T : Planes G) : Prop :=
  ∀ (x : X) (z : CVec (RealT B V x)), z ∈ T x →
    differential G x z ∈ reflected (Base01 B)

/-- The subbundle conditions defining an almost complex structure in §2. -/
structure AlmostLaw (T : Planes G) : Prop where
  relative : ∀ x, reflected (vertical01 G x) ≤ T x
  decomposition : ∀ x, IsCompl (T x) (reflected (T x))
  projects : ProjectsHolomorphically G T
  smooth : SmoothPlanes G T

abbrev Almost := {T : Planes G // AlmostLaw G T}

/-- A smooth complex-linear splitting of q over the antiholomorphic base. -/
structure OperatorLaw (d : OperatorMaps G) : Prop where
  section_eq : ∀ (x : X) (u : Base01 B), quotientDifferential G x (d x u) = u.val
  smooth : SmoothOperator G d

abbrev Dbar := {d : OperatorMaps G // OperatorLaw G d}

def conjugatePlanes (T : Planes G) : Planes G := fun x => reflected (T x)

omit [IsScalarTower ℝ ℂ B] in
private lemma conjugatePlanes_twice (T : Planes G) :
    conjugatePlanes G (conjugatePlanes G T) = T := by
  funext x
  exact reflected_twice (T x)

/-- The inverse image p⁻¹(im d) inside the complexified tangent bundle. -/
def inverseImage (d : OperatorMaps G) : Planes G := fun x =>
  (LinearMap.range (d x)).comap (vertical01 G x).mkQ

private lemma mem_inverseImage (d : OperatorMaps G) (x : X) (z : CVec (RealT B V x)) :
    z ∈ inverseImage G d x ↔ ∃ u : Base01 B, d x u = (vertical01 G x).mkQ z := Iff.rfl

/-- The canonical lift formula, including independence of the representative. -/
def Corresponds (T : Planes G) (d : OperatorMaps G) : Prop :=
  ∀ (x : X) (u : Base01 B) (z : CVec (RealT B V x)),
    d x u = (vertical01 G x).mkQ z ↔
      z ∈ reflected (T x) ∧ differential G x z = u.val

private lemma projects_negative {T : Planes G} (hp : ProjectsHolomorphically G T)
    (x : X) (z : CVec (RealT B V x)) (hz : z ∈ reflected (T x)) :
    differential G x z ∈ Base01 B := by
  have h : barV (differential G x (barV z)) ∈ Base01 B := hp x (barV z) hz
  rw [differential_bar, barV_barV] at h
  exact h

private lemma relative_negative (A : Almost G) (x : X) :
    vertical01 G x ≤ reflected (A.val x) := by
  intro z hz
  exact A.property.relative x (turn hz)

/-- The kernel of Df^C restricted to the negative plane is the negative
relative tangent. Match the real component with a relative J-graph vector.
The difference is purely imaginary and belongs to both complementary planes. -/
private lemma relative_kernel (A : Almost G) (x : X) (z : CVec (RealT B V x))
    (hz : z ∈ reflected (A.val x)) (h0 : differential G x z = 0) :
    z ∈ vertical01 G x := by
  let k : (proj G x).ker := ⟨vr z, congrArg vr h0⟩
  let w := vec k.val (G.J x k).val
  have hw : w ∈ vertical01 G x := (vertical_membership G x w).mpr ⟨k, rfl⟩
  have he : z = w := real_inj (A.property.decomposition x) hz
    (relative_negative G A x hw) rfl
  rw [he]
  exact hw

private lemma exists_lift (A : Almost G) (x : X) (u : Base01 B) :
    ∃ z : CVec (RealT B V x), z ∈ reflected (A.val x) ∧ differential G x z = u.val := by
  obtain ⟨a, ha⟩ := projection_onto G x (vr u.val)
  obtain ⟨z, hz, hr⟩ := real_surj (A.property.decomposition x) a
  refine ⟨z, hz, base_real_inj (projects_negative G A.property.projects x z hz) u.property ?_⟩
  change proj G x (vr z) = vr u.val
  rw [hr, ha]

/-- Choose lifts to construct the map. The kernel calculation proves that
all other lifts give exactly the same quotient element. -/
private lemma operator_at (A : Almost G) (x : X) :
    ∃ d : Base01 B →ₗ[ℂ] QuotientAt G x,
      ∀ (u : Base01 B) (z : CVec (RealT B V x)),
        d u = (vertical01 G x).mkQ z ↔
          z ∈ reflected (A.val x) ∧ differential G x z = u.val := by
  let H := reflected (A.val x)
  let s : Base01 B → CVec (RealT B V x) := fun u =>
    Classical.choose (exists_lift G A x u)
  have hs (u : Base01 B) : s u ∈ H ∧ differential G x (s u) = u.val :=
    Classical.choose_spec (exists_lift G A x u)
  have same (u : Base01 B) (z : CVec (RealT B V x))
      (hz : z ∈ H) (he : differential G x z = u.val) :
      (vertical01 G x).mkQ (s u) = (vertical01 G x).mkQ z := by
    apply (same_class G x (s u) z).mpr
    apply relative_kernel G A x _ (H.sub_mem (hs u).1 hz)
    rw [map_sub, (hs u).2, he, sub_self]
  let d : Base01 B →ₗ[ℂ] QuotientAt G x :=
    { toFun := fun u => (vertical01 G x).mkQ (s u)
      map_add' := by
        intro u v
        have h : differential G x (s u + s v) = (u + v).val := by
          rw [map_add, (hs u).2, (hs v).2]
          rfl
        exact (same (u + v) (s u + s v) (H.add_mem (hs u).1 (hs v).1) h).trans
          (map_add (vertical01 G x).mkQ (s u) (s v))
      map_smul' := by
        intro a u
        have h : differential G x (a • s u) = (a • u).val := by
          rw [map_smul, (hs u).2]
          rfl
        exact (same (a • u) (a • s u) (H.smul_mem a (hs u).1) h).trans
          (map_smul (vertical01 G x).mkQ a (s u)) }
  refine ⟨d, ?_⟩
  intro u z
  change (vertical01 G x).mkQ (s u) = (vertical01 G x).mkQ z ↔ _
  constructor
  · intro he
    have hn := (same_class G x z (s u)).mp he.symm
    have hm := H.add_mem (relative_negative G A x hn) (hs u).1
    rw [sub_add_cancel] at hm
    have hp : differential G x z = differential G x (s u) :=
      congrArg (quotientDifferential G x) he.symm
    exact ⟨hm, hp.trans (hs u).2⟩
  · rintro ⟨hz, he⟩
    exact same u z hz he

/-- Subtract a relative antiholomorphic vector to make the real vertical
coordinate zero. The adapted chart's Cauchy–Riemann identity makes this
subtraction invisible in the quotient coordinate. -/
private lemma smooth_forward (A : Almost G) {d : OperatorMaps G}
    (hr : Corresponds G A.val d) : SmoothOperator G d := by
  intro c
  obtain ⟨K, hK, hgraph⟩ := A.property.smooth c
  let ins : (B × V) × B → (B × V) × (B × V) := fun w => (w.1, w.2, 0)
  refine ⟨K ∘ ins, ?_, ?_⟩
  · have hi : ContDiff ℝ ∞ ins := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    exact hK.comp hi.contDiffOn (fun _ h => h)
  · intro x hx u z he
    obtain ⟨k, hk⟩ := vertical_direction G c x hx (fiberD c.total x (vr z))
    let n := vec k.val (G.J x k).val
    have hn : n ∈ vertical01 G x := (vertical_membership G x n).mpr ⟨k, rfl⟩
    have hq : d x u = (vertical01 G x).mkQ (z - n) := by
      rw [map_sub, (quotient_zero G x n).mpr hn, sub_zero]
      exact he
    obtain ⟨hz, hp⟩ := (hr x u (z - n)).mp hq
    have hb : proj G x (vr (z - n)) = vr u.val := congrArg vr hp
    have hv : fiberD c.total x (vr (z - n)) = 0 := by
      rw [vr_sub, map_sub]
      change fiberD c.total x (vr z) - fiberD c.total x k.val = 0
      rw [hk, sub_self]
    have hj : fiberD c.total x (vi n) = Complex.I • fiberD c.total x (vr z) :=
      (c.fiber_holomorphic x hx k).trans (congrArg (fun w : V => Complex.I • w) hk)
    have hh := hgraph x hx (barV (z - n)) hz
    rw [vr_barV, vi_barV, hb, hv, map_neg, smul_zero, zero_add,
      vi_sub, map_sub, hj] at hh
    calc
      Complex.I • fiberD c.total x (vr z) - fiberD c.total x (vi z) =
          -(fiberD c.total x (vi z) - Complex.I • fiberD c.total x (vr z)) := by abel
      _ = _ := hh

private lemma forward (A : Almost G) :
    ∃ d : Dbar G, Corresponds G A.val d.val := by
  let d : OperatorMaps G := fun x => Classical.choose (operator_at G A x)
  have hr : Corresponds G A.val d := fun x => Classical.choose_spec (operator_at G A x)
  refine ⟨⟨d, ⟨?_, smooth_forward G A hr⟩⟩, hr⟩
  intro x u
  obtain ⟨z, hz, hp⟩ := exists_lift G A x u
  rw [(hr x u z).mpr ⟨hz, hp⟩]
  exact hp

private lemma representative_projection (d : Dbar G) (x : X) (u : Base01 B)
    (z : CVec (RealT B V x)) (he : d.val x u = (vertical01 G x).mkQ z) :
    differential G x z = u.val := by
  have h := d.property.section_eq x u
  rw [he] at h
  exact h

private lemma contains_vertical (d : Dbar G) (x : X) :
    vertical01 G x ≤ inverseImage G d.val x := by
  intro z hz
  apply (mem_inverseImage G d.val x z).mpr
  refine ⟨0, ?_⟩
  rw [map_zero, (quotient_zero G x z).mpr hz]

private lemma inverse_rule (d : Dbar G) :
    Corresponds G (conjugatePlanes G (inverseImage G d.val)) d.val := by
  intro x u z
  change d.val x u = (vertical01 G x).mkQ z ↔
    z ∈ reflected (reflected (inverseImage G d.val x)) ∧ differential G x z = u.val
  rw [reflected_twice, mem_inverseImage]
  constructor
  · intro he
    exact ⟨⟨u, he⟩, representative_projection G d x u z he⟩
  · rintro ⟨⟨v, hv⟩, hp⟩
    have huv : u = v := Subtype.ext
      (hp.symm.trans (representative_projection G d x v z hv))
    rw [huv]
    exact hv

/-- The preimage of the splitting has one vector above each real tangent
vector. Existence uses a representative and a vertical correction. At zero,
the splitting identity forces the base vector to vanish, so the representative
lies in ker p and its relative J-graph is zero. -/
private lemma inverse_complement (d : Dbar G) (x : X) :
    IsCompl (reflected (inverseImage G d.val x)) (inverseImage G d.val x) := by
  let H := inverseImage G d.val x
  apply complementary H
  · intro a
    let u : Base01 B := ⟨vec (proj G x a) (Complex.I • proj G x a), rfl⟩
    obtain ⟨w, hw⟩ := (vertical01 G x).mkQ_surjective (d.val x u)
    have hwH : w ∈ H := (mem_inverseImage G d.val x w).mpr ⟨u, hw.symm⟩
    have he : proj G x (vr w) = proj G x a :=
      congrArg vr (representative_projection G d x u w hw.symm)
    let k : (proj G x).ker := ⟨a - vr w, by
      change proj G x (a - vr w) = 0
      rw [map_sub, he, sub_self]⟩
    let n := vec k.val (G.J x k).val
    have hn : n ∈ H := contains_vertical G d x
      ((vertical_membership G x n).mpr ⟨k, rfl⟩)
    refine ⟨n + w, H.add_mem hn hwH, ?_⟩
    change a - vr w + vr w = a
    exact sub_add_cancel _ _
  · intro z hz h0
    obtain ⟨u, hu⟩ := (mem_inverseImage G d.val x z).mp hz
    have hp := representative_projection G d x u z hu
    have hu0 : u = 0 := by
      apply Subtype.ext
      apply base_real_inj u.property (0 : Base01 B).property
      change vr u.val = 0
      rw [← hp]
      change proj G x (vr z) = 0
      rw [h0, map_zero]
    rw [hu0, map_zero] at hu
    have hn := (quotient_zero G x z).mp hu.symm
    obtain ⟨k, hk⟩ := (vertical_membership G x z).mp hn
    have hk0 : k = 0 := Subtype.ext ((congrArg vr hk).symm.trans h0)
    rw [hk, hk0, map_zero]
    rfl

private lemma inverse_projects (d : Dbar G) :
    ProjectsHolomorphically G (conjugatePlanes G (inverseImage G d.val)) := by
  intro x z hz
  have hm : barV z ∈ inverseImage G d.val x := hz
  obtain ⟨u, hu⟩ := (mem_inverseImage G d.val x (barV z)).mp hm
  change barV (differential G x z) ∈ Base01 B
  rw [← differential_bar, representative_projection G d x u (barV z) hu]
  exact u.property

/-- The inverse construction pulls the smooth quotient coefficient back
along the coordinate projection (b,v) ↦ b. -/
private lemma smooth_backward {T : Planes G} {d : OperatorMaps G}
    (hp : ProjectsHolomorphically G T) (hr : Corresponds G T d)
    (hd : SmoothOperator G d) : SmoothPlanes G T := by
  intro c
  obtain ⟨L, hL, hcoeff⟩ := hd c
  let drop : (B × V) × (B × V) → (B × V) × B := fun w => (w.1, w.2.1)
  refine ⟨L ∘ drop, ?_, ?_⟩
  · have hi : ContDiff ℝ ∞ drop :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    exact hL.comp hi.contDiffOn (fun _ h => h)
  · intro x hx z hz
    let u : Base01 B :=
      ⟨differential G x (barV z), projects_negative G hp x (barV z) (turn hz)⟩
    have he : d x u = (vertical01 G x).mkQ (barV z) :=
      (hr x u (barV z)).mpr ⟨turn hz, rfl⟩
    have hh := hcoeff x hx u (barV z) he
    change Complex.I • fiberD c.total x (vr z) - fiberD c.total x (-vi z) =
      L (c.total x, baseD c.base (f x) (proj G x (vr z))) at hh
    rw [map_neg, sub_neg_eq_add] at hh
    exact hh

private lemma backward (d : Dbar G) :
    AlmostLaw G (conjugatePlanes G (inverseImage G d.val)) := by
  have hp := inverse_projects G d
  refine ⟨?_, ?_, hp, smooth_backward G hp (inverse_rule G d) d.property.smooth⟩
  · intro x z hz
    exact contains_vertical G d x (show barV z ∈ vertical01 G x from hz)
  · intro x
    change IsCompl (reflected (inverseImage G d.val x))
      (reflected (reflected (inverseImage G d.val x)))
    rw [reflected_twice]
    exact inverse_complement G d x

private lemma identified_plane {T : Planes G} {d : OperatorMaps G}
    (hp : ProjectsHolomorphically G T) (hr : Corresponds G T d) :
    inverseImage G d = conjugatePlanes G T := by
  funext x
  apply SetLike.ext
  intro z
  rw [mem_inverseImage]
  constructor
  · rintro ⟨u, hu⟩
    exact ((hr x u z).mp hu).1
  · intro hz
    let u : Base01 B := ⟨differential G x z, projects_negative G hp x z hz⟩
    exact ⟨u, (hr x u z).mpr ⟨hz, rfl⟩⟩

private lemma operator_unique {T : Planes G} {d e : OperatorMaps G}
    (hd : Corresponds G T d) (he : Corresponds G T e) : d = e := by
  funext x
  apply LinearMap.ext
  intro u
  obtain ⟨z, hz⟩ := (vertical01 G x).mkQ_surjective (d x u)
  have h := (he x u z).mpr ((hd x u z).mp hz.symm)
  exact hz.symm.trans h.symm

section LieBrackets

omit [IsScalarTower ℝ ℂ B]

/-- The real Lie bracket in local coordinates. -/
def coordinateBracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E → E) (y : E) : E :=
  fderiv ℝ b y (a y) - fderiv ℝ a y (b y)

private lemma bracket_neg_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E → E) (y : E) (ha : DifferentiableAt ℝ a y) :
    coordinateBracket (-a) b y = -coordinateBracket a b y := by
  have he : fderiv ℝ (-a) y = -(fderiv ℝ a y) := ha.hasFDerivAt.neg.fderiv
  unfold coordinateBracket
  rw [he, Pi.neg_apply, map_neg]
  change -(fderiv ℝ b y (a y)) - -(fderiv ℝ a y (b y)) = _
  abel

private lemma bracket_neg_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E → E) (y : E) (hb : DifferentiableAt ℝ b y) :
    coordinateBracket a (-b) y = -coordinateBracket a b y := by
  have he : fderiv ℝ (-b) y = -(fderiv ℝ b y) := hb.hasFDerivAt.neg.fderiv
  unfold coordinateBracket
  rw [he, Pi.neg_apply, map_neg]
  change -(fderiv ℝ b y (a y)) - -(fderiv ℝ a y (b y)) = _
  abel

/-- Push both components of a complex vector through the inverse chart. -/
def chartVector (c : Coord G) (y a b : B × V) :
    CVec (RealT B V (c.total.symm y)) :=
  vec (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) c.total.symm y a)
      (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) c.total.symm y b)

private lemma chartVector_neg (c : Coord G) (y a b : B × V) :
    chartVector G c y a (-b) = barV (chartVector G c y a b) := by
  apply vec_ext
  · rfl
  · exact map_neg (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) c.total.symm y) b

/-- Closure under brackets of arbitrary smooth local sections. The adapted
charts cover X. The factors 1/2 account for the normalization (a + i b)/2
of CVec in the complex-bilinear extension of the real Lie bracket. -/
def BracketClosed (T : Planes G) : Prop :=
  ∀ (c : Coord G) (U : Set (B × V)), IsOpen U → U ⊆ c.total.target →
    ∀ a b r s : B × V → B × V,
      ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b U →
      ContDiffOn ℝ ∞ r U → ContDiffOn ℝ ∞ s U →
      (∀ y ∈ U, chartVector G c y (a y) (b y) ∈ T (c.total.symm y)) →
      (∀ y ∈ U, chartVector G c y (r y) (s y) ∈ T (c.total.symm y)) →
      ∀ y ∈ U, chartVector G c y
        ((2 : ℝ)⁻¹ • (coordinateBracket a r y - coordinateBracket b s y))
        ((2 : ℝ)⁻¹ • (coordinateBracket a s y + coordinateBracket b r y)) ∈
          T (c.total.symm y)

private lemma closed_conjugate (T : Planes G) (h : BracketClosed G T) :
    BracketClosed G (conjugatePlanes G T) := by
  intro c U hU hsub a b r s ha hb hr hs h₁ h₂ y hy
  have h₁' : ∀ w ∈ U, chartVector G c w (a w) ((-b) w) ∈ T (c.total.symm w) := by
    intro w hw
    rw [Pi.neg_apply, chartVector_neg]
    exact h₁ w hw
  have h₂' : ∀ w ∈ U, chartVector G c w (r w) ((-s) w) ∈ T (c.total.symm w) := by
    intro w hw
    rw [Pi.neg_apply, chartVector_neg]
    exact h₂ w hw
  have H := h c U hU hsub a (-b) r (-s) ha hb.neg hr hs.neg h₁' h₂' y hy
  have db : DifferentiableAt ℝ b y :=
    (hb.differentiableOn (by simp) y hy).differentiableAt (hU.mem_nhds hy)
  have ds : DifferentiableAt ℝ s y :=
    (hs.differentiableOn (by simp) y hy).differentiableAt (hU.mem_nhds hy)
  have hreal : coordinateBracket (-b) (-s) y = coordinateBracket b s y := by
    rw [bracket_neg_left b (-s) y db, bracket_neg_right b s y ds, neg_neg]
  have him : coordinateBracket a (-s) y + coordinateBracket (-b) r y =
      -(coordinateBracket a s y + coordinateBracket b r y) := by
    rw [bracket_neg_right a s y ds, bracket_neg_left b r y db]
    abel
  rw [hreal, him, smul_neg, chartVector_neg] at H
  exact H

private lemma bracket_conjugation (T : Planes G) :
    BracketClosed G T ↔ BracketClosed G (conjugatePlanes G T) := by
  constructor
  · exact closed_conjugate G T
  · intro h
    have h' := closed_conjugate G (conjugatePlanes G T) h
    rw [conjugatePlanes_twice] at h'
    exact h'

end LieBrackets

/-- Proposition 2.6. The unique equivalence obeying the quotient lift
formula recovers the positive plane by conjugating p⁻¹(im d). The last
conjunct identifies integrability by closure under the actual local Lie
brackets of the two distributions. -/
theorem canonicalEquivalence :
    ∃! e : Almost G ≃ Dbar G, ∀ A : Almost G,
      Corresponds G A.val (e A).val ∧
      inverseImage G (e A).val = conjugatePlanes G A.val ∧
      (BracketClosed G A.val ↔ BracketClosed G (inverseImage G (e A).val)) := by
  let F : Almost G → Dbar G := fun A => Classical.choose (forward G A)
  have hF (A : Almost G) : Corresponds G A.val (F A).val :=
    Classical.choose_spec (forward G A)
  let R : Dbar G → Almost G := fun d =>
    ⟨conjugatePlanes G (inverseImage G d.val), backward G d⟩
  let e : Almost G ≃ Dbar G :=
    { toFun := F
      invFun := R
      left_inv := by
        intro A
        apply Subtype.ext
        change conjugatePlanes G (inverseImage G (F A).val) = A.val
        rw [identified_plane G A.property.projects (hF A), conjugatePlanes_twice]
      right_inv := by
        intro d
        apply Subtype.ext
        exact operator_unique G (hF (R d)) (inverse_rule G d) }
  refine ⟨e, ?_, ?_⟩
  · intro A
    have h : Corresponds G A.val (e A).val := hF A
    have hp := identified_plane G A.property.projects h
    refine ⟨h, hp, ?_⟩
    rw [hp]
    exact bracket_conjugation G A.val
  · intro e' he'
    apply Equiv.ext
    intro A
    apply Subtype.ext
    exact operator_unique G (he' A).1 (hF A)

end NzLean.Foundations.Proposition26

end
