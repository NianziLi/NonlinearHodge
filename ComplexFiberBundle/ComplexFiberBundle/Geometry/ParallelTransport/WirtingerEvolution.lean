import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalLiftThroughAnyTime
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv:2602.13838v3, proof of Lemma 3.15, equation dbarz_ODE.

This file proves the differentiation step for a real smooth evolution, including
one-sided time derivatives. The two Wirtinger Jacobians are evaluated on
arbitrary coordinate vectors, so the equations also give every matrix column.
-/

open Set Filter
open scoped Topology ContDiff
open NzLean.HolomorphicConnections.RealBundleTransport (Coord)

namespace ComplexFiberBundle.Geometry.ParallelTransport.Wirtinger

noncomputable section

set_option maxHeartbeats 2700000

section RealVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth ambient representative of the evolution near a point of the
closed time interval. Only its germ on the interval is prescribed. -/
def SmoothExtension (Z : ℝ → E → E) (J : Set ℝ) (t : ℝ) (u : E) : Prop :=
  ∃ G : ℝ × E → E, ContDiffAt ℝ ∞ G (t,u) ∧
    ∀ᶠ q in 𝓝 (t,u), q.1 ∈ J → Z q.1 q.2 = G q

/-- Symmetry of the second real derivative exchanges the time direction
and an initial-value direction. The equation need only hold at the time
under consideration for all nearby initial values. -/
private theorem timeVariation {G : ℝ × E → E} {F : E → E} {t : ℝ} {u : E}
    {S : Set ℝ} (ht : UniqueDiffWithinAt ℝ S t)
    (hG : ContDiffAt ℝ ∞ G (t,u)) (hF : DifferentiableAt ℝ F (G (t,u)))
    (h : ∀ᶠ y in 𝓝 u, HasDerivWithinAt (fun r => G (r,y)) (F (G (t,y))) S t)
    (v : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => G (s,y)) u v)
      (fderiv ℝ F (G (t,u)) (fderiv ℝ (fun y => G (t,y)) u v)) t := by
  let a : ℝ × E := (1,0)
  let b : ℝ × E := (0,v)
  let J := fderiv ℝ G
  have g : ContDiffAt ℝ 1 G (t,u) := hG.of_le (by simp)
  have near := g.eventually (by simp)
  have j : DifferentiableAt ℝ J (t,u) :=
    (hG.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have evalD (c : ℝ × E) : HasFDerivAt (fun p => J p c)
      ((ContinuousLinearMap.apply ℝ E c).comp (fderiv ℝ J (t,u))) (t,u) :=
    (ContinuousLinearMap.apply ℝ E c).hasFDerivAt.comp (t,u) j.hasFDerivAt
  have line (x : E) : HasDerivAt (fun r => (r,x)) a t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have inc (s : ℝ) := (hasFDerivAt_const (𝕜 := ℝ) s u).prodMk (hasFDerivAt_id u)
  have germ : (fun y => J (t,y) a) =ᶠ[𝓝 u] fun y => F (G (t,y)) := by
    filter_upwards [h, (inc t).continuousAt.eventually near] with y hy hg
    have dh : HasDerivWithinAt (fun r => G (r,y)) (J (t,y) a) S t :=
      ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (line y)).hasDerivWithinAt
    exact (dh.derivWithin ht).symm.trans (hy.derivWithin ht)
  have space : (fun s => fderiv ℝ (fun y => G (s,y)) u v) =ᶠ[𝓝 t]
      fun s => J (s,u) b := by
    filter_upwards [(line u).continuousAt.eventually near] with s hs
    exact congrArg (fun L : E →L[ℝ] E => L v)
      ((hs.differentiableAt one_ne_zero).hasFDerivAt.comp u (inc s)).fderiv
  have eq := ((evalD a).comp u (inc t)).fderiv.symm.trans
    (germ.fderiv_eq.trans (hF.hasFDerivAt.comp u
      ((g.differentiableAt one_ne_zero).hasFDerivAt.comp u (inc t))).fderiv)
  have key : fderiv ℝ J (t,u) a b = fderiv ℝ F (G (t,u)) (J (t,u) b) :=
    (hG.isSymmSndFDerivAt (by simp) a b).trans
      (congrArg (fun L : E →L[ℝ] E => L v) eq)
  have now : fderiv ℝ (fun y => G (t,y)) u v = J (t,u) b := space.self_of_nhds
  rw [now, ← key]
  exact ((evalD b).comp_hasDerivAt t (line u)).congr_of_eventuallyEq space

/-- Transfer the calculation on the ambient representative back to the
actual evolution, using a product neighborhood to compare its spatial germs. -/
private theorem directionalVariation {Z : ℝ → E → E} {F : E → E}
    {J : Set ℝ} {t : ℝ} {u : E} (ht : t ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J t) (hs : SmoothExtension Z J t u)
    (hF : DifferentiableAt ℝ F (Z t u))
    (h : ∀ᶠ y in 𝓝 u, HasDerivWithinAt (fun r => Z r y) (F (Z t y)) J t)
    (v : E) :
    HasDerivWithinAt (fun r => fderiv ℝ (Z r) u v)
      (fderiv ℝ F (Z t u) (fderiv ℝ (Z t) u v)) J t := by
  obtain ⟨G,hG,he⟩ := hs
  have hmem : {q : ℝ × E | q.1 ∈ J → Z q.1 q.2 = G q} ∈ 𝓝 (t,u) := he
  rw [nhds_prod_eq] at hmem
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hmem
  have rect (r : ℝ) (hr : r ∈ U) (hrJ : r ∈ J) (y : E) (hy : y ∈ V) :
      Z r y = G (r,y) :=
    hUV (show (r,y) ∈ U ×ˢ V from ⟨hr,hy⟩) hrJ
  have dx (r : ℝ) (hr : r ∈ U) (hrJ : r ∈ J) :
      fderiv ℝ (Z r) u = fderiv ℝ (fun y => G (r,y)) u := by
    have e : Z r =ᶠ[𝓝 u] fun y => G (r,y) := by
      filter_upwards [hV] with y hy
      exact rect r hr hrJ y hy
    exact e.fderiv_eq
  have htU : t ∈ U := mem_of_mem_nhds hU
  have hg : ∀ᶠ y in 𝓝 u,
      HasDerivWithinAt (fun r => G (r,y)) (F (G (t,y))) J t := by
    filter_upwards [hV,h] with y hy dh
    rw [← rect t htU ht y hy]
    refine dh.congr_of_eventuallyEq ?_ (rect t htU ht y hy).symm
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU,self_mem_nhdsWithin] with r hr hrJ
    exact (rect r hr hrJ y hy).symm
  have heq := rect t htU ht u (mem_of_mem_nhds hV)
  rw [heq] at hF
  have dv := timeVariation hJ hG hF hg v
  rw [heq,dx t htU ht]
  refine dv.hasDerivWithinAt.congr_of_eventuallyEq ?_
    (congrArg (fun L : E →L[ℝ] E => L v) (dx t htU ht))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU,self_mem_nhdsWithin] with r hr hrJ
  exact congrArg (fun L : E →L[ℝ] E => L v) (dx r hr hrJ)

end RealVariation

open Complex

variable {m : ℕ}

/-- The complex-linear part of a real derivative. -/
def holD (D : Coord m →L[ℝ] Coord m) (v : Coord m) : Coord m :=
  (2 : ℝ)⁻¹ • (D v - I • D (I • v))

/-- The conjugate-linear part, acting on an actual tangent vector. -/
def barD (D : Coord m →L[ℝ] Coord m) (v : Coord m) : Coord m :=
  (2 : ℝ)⁻¹ • (D v + I • D (I • v))

/-- Action of the matrix of Wirtinger derivatives with respect to z. -/
def dz (g : Coord m → Coord m) (u v : Coord m) : Coord m :=
  holD (fderiv ℝ g u) v

/-- Action of the matrix of Wirtinger derivatives with respect to conjugate z.
Conjugating the argument converts the conjugate-linear part to matrix action. -/
def dbar (g : Coord m → Coord m) (u v : Coord m) : Coord m :=
  barD (fderiv ℝ g u) (star v)

private theorem barChain (A D : Coord m →L[ℝ] Coord m) (v : Coord m) :
    barD (A.comp D) v = holD A (barD D v) + barD A (holD D v) := by
  simp only [barD,holD,ContinuousLinearMap.comp_apply,smul_comm I ((2 : ℝ)⁻¹),
    smul_add,smul_sub,smul_smul,I_mul_I,neg_smul,one_smul,map_smul,map_add,
    map_sub,map_neg]
  module

private theorem barVariation {Z : ℝ → Coord m → Coord m} {F : Coord m → Coord m}
    {J : Set ℝ} {t : ℝ} {u : Coord m} (ht : t ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J t) (hs : SmoothExtension Z J t u)
    (hF : DifferentiableAt ℝ F (Z t u))
    (h : ∀ᶠ y in 𝓝 u, HasDerivWithinAt (fun r => Z r y) (F (Z t y)) J t)
    (v : Coord m) :
    HasDerivWithinAt (fun r => dbar (Z r) u v)
      (dz F (Z t u) (dbar (Z t) u v) +
       dbar F (Z t u) (star (dz (Z t) u (star v)))) J t := by
  let A := fderiv ℝ F (Z t u)
  let D := fderiv ℝ (Z t) u
  have d (w : Coord m) :
      HasDerivWithinAt (fun r => fderiv ℝ (Z r) u w) (A (D w)) J t :=
    directionalVariation ht hJ hs hF h w
  let rot : Coord m →L[ℝ] Coord m := I • ContinuousLinearMap.id ℝ (Coord m)
  let half : Coord m →L[ℝ] Coord m := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Coord m)
  have hrot := rot.hasFDerivAt.comp_hasDerivWithinAt t (d (I • star v))
  have hb : HasDerivWithinAt (fun r => dbar (Z r) u v)
      (barD (A.comp D) (star v)) J t :=
    half.hasFDerivAt.comp_hasDerivWithinAt t ((d (star v)).add hrot)
  rw [barChain] at hb
  unfold dbar dz
  rw [star_star]
  exact hb

private theorem initialParts {g : Coord m → Coord m} {u : Coord m}
    (he : g =ᶠ[𝓝 u] id) (v : Coord m) : dz g u v = v ∧ dbar g u v = 0 := by
  have hid : fderiv ℝ g u = ContinuousLinearMap.id ℝ (Coord m) :=
    he.fderiv_eq.trans (hasFDerivAt_id (𝕜 := ℝ) u).fderiv
  unfold dz dbar
  rw [hid]
  constructor
  · simp only [holD,ContinuousLinearMap.id_apply,smul_smul,I_mul_I,neg_smul,one_smul]
    module
  · simp only [barD,ContinuousLinearMap.id_apply,smul_smul,I_mul_I,neg_smul,
      one_smul,add_neg_cancel,smul_zero]

private theorem dz_zero (g : Coord m → Coord m) (u : Coord m) : dz g u 0 = 0 := by
  simp only [dz,holD,smul_zero,map_zero,sub_zero]

/-- The antiholomorphic variational equation on a closed time interval.
For the matrix P, its entrywise conjugate acts by v ↦ star (P (star v)). -/
theorem evolution {a b : ℝ} {V : Set (Coord m)}
    {Z F : ℝ → Coord m → Coord m} (hab : a < b) (hV : IsOpen V)
    (hs : ∀ t ∈ Icc a b, ∀ u ∈ V, SmoothExtension Z (Icc a b) t u)
    (h0 : ∀ u ∈ V, Z a u = u)
    (hode : ∀ t ∈ Icc a b, ∀ u ∈ V,
      DifferentiableAt ℝ (F t) (Z t u) ∧
      HasDerivWithinAt (fun r => Z r u) (F t (Z t u)) (Icc a b) t) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Coord m => Z q.1 q.2) (Icc a b ×ˢ V) ∧
    ∀ u ∈ V,
      (∀ v, dz (Z a) u v = v ∧ dbar (Z a) u v = 0) ∧
      (∀ t ∈ Icc a b, ∀ v,
        HasDerivWithinAt (fun r => dbar (Z r) u v)
          (dz (F t) (Z t u) (dbar (Z t) u v) +
           dbar (F t) (Z t u) (star (dz (Z t) u (star v)))) (Icc a b) t) ∧
      ∀ v, HasDerivWithinAt (fun r => dbar (Z r) u v)
        (dbar (F a) u v) (Ici a) a := by
  constructor
  · rintro ⟨t,u⟩ ⟨ht,hu⟩
    obtain ⟨G,hG,he⟩ := hs t ht u hu
    refine hG.contDiffWithinAt.congr_of_eventuallyEq ?_ (he.self_of_nhds ht)
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with q hq heq
    exact heq hq.1
  · intro u hu
    have he : Z a =ᶠ[𝓝 u] id := by
      filter_upwards [hV.mem_nhds hu] with y hy
      exact h0 y hy
    have hi := initialParts he
    have hv (t : ℝ) (ht : t ∈ Icc a b) (v : Coord m) :
        HasDerivWithinAt (fun r => dbar (Z r) u v)
          (dz (F t) (Z t u) (dbar (Z t) u v) +
           dbar (F t) (Z t u) (star (dz (Z t) u (star v)))) (Icc a b) t := by
      refine barVariation ht (uniqueDiffOn_Icc hab t ht) (hs t ht u hu)
        (hode t ht u hu).1 ?_ v
      filter_upwards [hV.mem_nhds hu] with y hy
      exact (hode t ht y hy).2
    refine ⟨hi,hv,?_⟩
    intro v
    have hd := hv a ⟨le_rfl,hab.le⟩ v
    rw [h0 u hu,(hi v).2,(hi (star v)).1,star_star,dz_zero,zero_add] at hd
    simpa only [HasDerivWithinAt,nhdsWithin_Icc_eq_nhdsGE hab] using hd

end

end ComplexFiberBundle.Geometry.ParallelTransport.Wirtinger
