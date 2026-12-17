import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalChartDifferential
import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalConnectionLocalForms
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section

open Filter
open scoped Manifold Topology
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.HolomorphicConnections.AssociatedLiftChartChange

/- Holomorphic connections, §3, Corollary 3.2, line 1106.
   This is the local quotient and change-of-section calculation underlying
   the associated connection. The infinitesimal left action has positive
   sign and the principal horizontal graph has negative vertical component.
   X denotes the total space of the principal bundle. -/

section Differentials

variable {E : Type*} {F : Type*} {H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {DE : Type*} {DF : Type*} {DH : Type*}
  [TopologicalSpace DE] [TopologicalSpace DF] [TopologicalSpace DH]
  {M : Type*} {N : Type*} {R : Type*}
  [TopologicalSpace M] [ChartedSpace DE M]
  [TopologicalSpace N] [ChartedSpace DF N]
  [TopologicalSpace R] [ChartedSpace DH R]

/-- The manifold differential on the underlying tangent models. Keeping
    the chart spaces separate preserves the product chart instances. -/
def td (I : ModelWithCorners ℂ E DE) (J : ModelWithCorners ℂ F DF)
    (f : M → N) (x : M) : E →L[ℂ] F := mfderiv I J f x

variable {I : ModelWithCorners ℂ E DE} {J : ModelWithCorners ℂ F DF}
  {K : ModelWithCorners ℂ H DH}

theorem td_comp {f : M → N} {g : N → R} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J K g (f x))
    (v : E) : td I K (g ∘ f) x v = td J K g (f x) (td I J f x v) := by
  exact congrArg (fun L : E →L[ℂ] H => L v) (mfderiv_comp x hg hf)

theorem td_pair {f : M → N} {g : M → R} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt I K g x)
    (v : E) : td I (J.prod K) (fun p => (f p, g p)) x v =
      (td I J f x v, td I K g x v) := by
  exact congrArg (fun L : E →L[ℂ] (F × H) => L v)
    (hf.hasMFDerivAt.prodMk hg.hasMFDerivAt).mfderiv

theorem td_id (I : ModelWithCorners ℂ E DE) (x : M) (v : E) :
    td I I (id : M → M) x v = v := by
  unfold td
  rw [mfderiv_id]
  rfl

theorem td_const (I : ModelWithCorners ℂ E DE) (J : ModelWithCorners ℂ F DF)
    (x : M) (c : N) (v : E) : td I J (fun _ : M => c) x v = 0 := by
  unfold td
  rw [mfderiv_const]
  rfl

theorem td_congr (I : ModelWithCorners ℂ E DE) (J : ModelWithCorners ℂ F DF)
    {f g : M → N} {x : M} (h : f =ᶠ[𝓝 x] g) :
    td I J f x = td I J g x := by
  unfold td
  apply Filter.EventuallyEq.mfderiv_eq
  exact h

/-- Split a tangent vector to a product into its coordinate directions. -/
theorem td_split {f : M × N → R} {x : M} {y : N}
    (hf : MDifferentiableAt (I.prod J) K f (x, y)) (v : E) (w : F) :
    td (I.prod J) K f (x, y) (v, w) =
      td I K (fun t => f (t, y)) x v + td J K (fun t => f (x, t)) y w := by
  have hi : MDifferentiableAt I I (id : M → M) x := mdifferentiableAt_id
  have hj : MDifferentiableAt J J (id : N → N) y := mdifferentiableAt_id
  have cy : MDifferentiableAt I J (fun _ : M => y) x := mdifferentiableAt_const
  have cx : MDifferentiableAt J I (fun _ : N => x) y := mdifferentiableAt_const
  have a := td_comp (hi.prodMk cy) hf v
  have b := td_comp (cx.prodMk hj) hf w
  rw [td_pair hi cy, td_id, td_const] at a
  rw [td_pair cx hj, td_const, td_id] at b
  have ha : td (I.prod J) K f (x, y) (v, 0) =
      td I K (fun t => f (t, y)) x v := a.symm
  have hb : td (I.prod J) K f (x, y) (0, w) =
      td J K (fun t => f (x, t)) y w := b.symm
  have e : (v, w) = (v, (0 : F)) + ((0 : E), w) :=
    Prod.ext (add_zero v).symm (zero_add w).symm
  rw [e, map_add, ha, hb]

end Differentials

universe u w

section Maps

variable (B G Y : ComplexManifold.{u}) [Group G.carrier]
  [MulAction G.carrier Y.carrier]

/-- The action with the group variable last for partial differentiation. -/
def act (p : Y.carrier × G.carrier) : Y.carrier := p.2 • p.1

/-- Joint holomorphicity in the complex analytic manifold convention. -/
abbrev HolomorphicAction : Prop :=
  ContMDiff ((MI Y).prod (MI G)) (MI Y) ⊤ (act G Y)

/-- The differential of the orbit map at the identity. Its value on ξ is
    the velocity of the orbit of the exponential curve with velocity ξ. -/
def rho (y : Y.carrier) : TLin G Y :=
  modelD G Y (fun h : G.carrier => h • y) 1

/-- The associated horizontal graph with its negative vertical component. -/
def lift (a : TLin B G) (y : Y.carrier) :
    B.model →L[ℂ] (B.model × Y.model) :=
  (ContinuousLinearMap.id ℂ B.model).prod (-((rho G Y y).comp a))

/-- For a principal chart r this gives the quotient in associated
    coordinates. For the graph of g it gives the coordinate change. -/
def imageMap {M : Type*} (r : M → B.carrier × G.carrier)
    (p : M × Y.carrier) : B.carrier × Y.carrier :=
  ((r p.1).1, (r p.1).2 • p.2)

def changeMap (g : B.carrier → G.carrier) :
    B.carrier × Y.carrier → B.carrier × Y.carrier :=
  imageMap B G Y (fun s : B.carrier => (s, g s))

/-- The infinitesimal action in the fixed fiber coordinates centered at y.
    The target differential converts the moving tangent frame into these
    fixed coordinates. -/
def framedRho (y : Y.carrier) (z : Y.model) : TLin G Y :=
  let c := chartAt Y.model y
  (td (MI Y) (MI Y) c (c.symm z)).comp (rho G Y (c.symm z))

end Maps

section ActionCalculus

variable {X B G Y : ComplexManifold.{u}} [Group G.carrier]
  [MulAction G.carrier Y.carrier]

theorem act_hol (A : HolomorphicAction G Y) (y : Y.carrier) (h : G.carrier) :
    MDifferentiableAt ((MI Y).prod (MI G)) (MI Y) (act G Y) (y, h) :=
  (A (y, h)).mdifferentiableAt (by simp)

theorem orbit_hol (A : HolomorphicAction G Y) (y : Y.carrier) (h : G.carrier) :
    MDifferentiableAt (MI G) (MI Y) (fun k : G.carrier => k • y) h :=
  (act_hol A y h).comp h (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

theorem move_hol (A : HolomorphicAction G Y) (h : G.carrier) (y : Y.carrier) :
    MDifferentiableAt (MI Y) (MI Y) (fun z : Y.carrier => h • z) y := by
  have hi : MDifferentiableAt (MI Y) (MI Y) (id : Y.carrier → Y.carrier) y :=
    mdifferentiableAt_id
  have hh : MDifferentiableAt (MI Y) (MI G) (fun _ : Y.carrier => h) y :=
    mdifferentiableAt_const
  change MDifferentiableAt (MI Y) (MI Y)
    (act G Y ∘ (fun z : Y.carrier => (z, h))) y
  exact (act_hol A y h).comp y (hi.prodMk hh)

/-- The intrinsic definition of ρ computes the action velocity for every
    holomorphic curve through the identity, including the exponential. -/
theorem orbit_velocity (A : HolomorphicAction G Y) (y : Y.carrier)
    (c : ℂ → G.carrier) (hc : MDifferentiableAt 𝓘(ℂ,ℂ) (MI G) c 0)
    (he : c 0 = 1) :
    td 𝓘(ℂ,ℂ) (MI Y) ((fun k : G.carrier => k • y) ∘ c) 0 1 =
      rho G Y y (td 𝓘(ℂ,ℂ) (MI G) c 0 1) := by
  have m := td_comp hc (orbit_hol A y (c 0)) 1
  rw [he] at m
  exact m

/-- Differentiate the base and fiber variables separately. -/
theorem imageMap_d {E : Type*} {D : Type*} {M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace D] [TopologicalSpace M] [ChartedSpace D M]
    {I : ModelWithCorners ℂ E D} (A : HolomorphicAction G Y)
    {r : M → B.carrier × G.carrier} {x : M}
    (hr : MDifferentiableAt I ((MI B).prod (MI G)) r x)
    (y : Y.carrier) (u : E) (z : Y.model) :
    td (I.prod (MI Y)) ((MI B).prod (MI Y)) (imageMap B G Y r) (x, y) (u, z) =
      ((td I ((MI B).prod (MI G)) r x u).1,
       td (MI G) (MI Y) (fun k : G.carrier => k • y) (r x).2
         (td I ((MI B).prod (MI G)) r x u).2 +
       td (MI Y) (MI Y) (fun t : Y.carrier => (r x).2 • t) y z) := by
  let b : M → B.carrier := fun t => (r t).1
  let k : M → G.carrier := fun t => (r t).2
  have hb : MDifferentiableAt I (MI B) b x :=
    (show MDifferentiableAt ((MI B).prod (MI G)) (MI B) Prod.fst (r x) from
      mdifferentiableAt_fst).comp x hr
  have hk : MDifferentiableAt I (MI G) k x :=
    (show MDifferentiableAt ((MI B).prod (MI G)) (MI G) Prod.snd (r x) from
      mdifferentiableAt_snd).comp x hr
  have hp : MDifferentiableAt (I.prod (MI Y)) I Prod.fst (x, y) :=
    mdifferentiableAt_fst
  have hq : MDifferentiableAt (I.prod (MI Y)) (MI Y) Prod.snd (x, y) :=
    mdifferentiableAt_snd
  have hf : MDifferentiableAt (I.prod (MI Y)) ((MI B).prod (MI Y))
      (imageMap B G Y r) (x, y) :=
    (hb.comp (x, y) hp).prodMk ((act_hol A y (k x)).comp (x, y)
      (hq.prodMk (hk.comp (x, y) hp)))
  have hd : td I ((MI B).prod (MI G)) r x u =
      (td I (MI B) b x u, td I (MI G) k x u) := td_pair hb hk u
  have h₁ : td I ((MI B).prod (MI Y))
      (fun t : M => imageMap B G Y r (t, y)) x u =
      (td I (MI B) b x u,
       td (MI G) (MI Y) (fun h : G.carrier => h • y) (k x)
         (td I (MI G) k x u)) := by
    have m := td_pair hb ((orbit_hol A y (k x)).comp x hk) u
    rw [td_comp hk (orbit_hol A y (k x))] at m
    exact m
  have h₂ : td (MI Y) ((MI B).prod (MI Y))
      (fun t : Y.carrier => imageMap B G Y r (x, t)) y z =
      (0, td (MI Y) (MI Y) (fun t : Y.carrier => k x • t) y z) := by
    have hc : MDifferentiableAt (MI Y) (MI B) (fun _ : Y.carrier => b x) y :=
      mdifferentiableAt_const
    have m := td_pair hc (move_hol A (k x) y) z
    rw [td_const] at m
    exact m
  rw [td_split hf, h₁, h₂, hd]
  exact Prod.ext (add_zero _) rfl

/-- The orbit through hy is the orbit through y precomposed with R_h. -/
theorem orbit_right (P : PrincipalGeometry X B G) (A : HolomorphicAction G Y)
    (h : G.carrier) (y : Y.carrier) (u : G.model) :
    td (MI G) (MI Y) (fun k : G.carrier => k • y) h (rightTangent G h u) =
      rho G Y (h • y) u := by
  have e : (fun k : G.carrier => k • y) ∘ (fun k => k * h) =
      (fun k : G.carrier => k • (h • y)) := funext fun k => mul_smul k h y
  have m : td (MI G) (MI Y)
      ((fun k : G.carrier => k • y) ∘ (fun k => k * h)) 1 u =
      td (MI G) (MI Y) (fun k : G.carrier => k • y) (1 * h)
        (rightTangent G h u) :=
    td_comp (P.rightMultiplication_holomorphic h 1) (orbit_hol A y (1 * h)) u
  rw [e, one_mul] at m
  exact m.symm

/-- Right translation by g⁻¹ expresses the group direction at the identity. -/
theorem orbit_log (P : PrincipalGeometry X B G) (A : HolomorphicAction G Y)
    (g : G.carrier) (y : Y.carrier) (u : G.model) :
    td (MI G) (MI Y) (fun k : G.carrier => k • y) g u =
      rho G Y (g • y) (td (MI G) (MI G) (fun k : G.carrier => k * g⁻¹) g u) := by
  have e : (fun k : G.carrier => k • (g • y)) ∘ (fun k => k * g⁻¹) =
      (fun k : G.carrier => k • y) := by
    funext k
    change (k * g⁻¹) • (g • y) = k • y
    rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
  have m : td (MI G) (MI Y)
      ((fun k : G.carrier => k • (g • y)) ∘ (fun k => k * g⁻¹)) g u =
      td (MI G) (MI Y) (fun k : G.carrier => k • (g • y)) (g * g⁻¹)
        (td (MI G) (MI G) (fun k : G.carrier => k * g⁻¹) g u) :=
    td_comp (P.rightMultiplication_holomorphic g⁻¹ g)
      (orbit_hol A (g • y) (g * g⁻¹)) u
  rw [e, mul_inv_cancel] at m
  exact m

/-- Differentiate the conjugation identity for the action. The existing
    adInv evaluated at g⁻¹ is Ad_g in the paper's convention. -/
theorem rho_equivariant (P : PrincipalGeometry X B G) (A : HolomorphicAction G Y)
    (g : G.carrier) (y : Y.carrier) (u : G.model) :
    td (MI Y) (MI Y) (fun z : Y.carrier => g • z) y (rho G Y y u) =
      rho G Y (g • y) (adInv G g⁻¹ u) := by
  have hl : MDifferentiableAt (MI G) (MI G) (fun k : G.carrier => g * k) 1 :=
    (P.mul_hol (g, 1)).comp (1 : G.carrier)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hc : MDifferentiableAt (MI G) (MI G) (inverseConjugation G g⁻¹) 1 := by
    have e : inverseConjugation G g⁻¹ =
        (fun k : G.carrier => k * g⁻¹) ∘ (fun k => g * k) := by
      funext k
      change (g⁻¹)⁻¹ * (k * g⁻¹) = g * k * g⁻¹
      rw [inv_inv, mul_assoc]
    rw [e]
    exact (P.rightMultiplication_holomorphic g⁻¹ (g * 1)).comp (1 : G.carrier) hl
  have e : (fun k : G.carrier => k • (g • y)) ∘ inverseConjugation G g⁻¹ =
      (fun z : Y.carrier => g • z) ∘ (fun k : G.carrier => k • y) := by
    funext k
    change inverseConjugation G g⁻¹ k • (g • y) = g • (k • y)
    have ek : inverseConjugation G g⁻¹ k * g = g * k := by
      unfold inverseConjugation
      rw [inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    rw [← mul_smul, ek, mul_smul]
  have ee : inverseConjugation G g⁻¹ 1 = 1 := by simp [inverseConjugation]
  have m₁ : td (MI G) (MI Y)
      ((fun z : Y.carrier => g • z) ∘ (fun k : G.carrier => k • y)) 1 u =
      td (MI Y) (MI Y) (fun z : Y.carrier => g • z) ((1 : G.carrier) • y)
        (rho G Y y u) :=
    td_comp (orbit_hol A y 1) (move_hol A g ((1 : G.carrier) • y)) u
  have m₂ := td_comp hc (orbit_hol A (g • y) (inverseConjugation G g⁻¹ 1)) u
  rw [one_smul] at m₁
  rw [e, ee] at m₂
  exact m₁.symm.trans m₂

/-- The group derivative of the analytic chart expression of the action
    varies holomorphically in the fiber coordinate. -/
theorem framedRho_hol (A : HolomorphicAction G Y) (y : Y.carrier) :
    DifferentiableAt ℂ (framedRho G Y y) ((chartAt Y.model y) y) := by
  let c := chartAt Y.model y
  let k := chartAt G.model (1 : G.carrier)
  let u := k 1
  let f : Y.model → G.model → Y.model := fun z t => c (k.symm t • c.symm z)
  have hA : ContMDiffAt ((MI Y).prod (MI G)) (MI Y) ⊤ (act G Y) (y, 1) :=
    A (y, 1)
  rw [contMDiffAt_iff] at hA
  have h := hA.2
  change ContDiffWithinAt ℂ ⊤ (fun p : Y.model × G.model =>
      (chartAt Y.model ((1 : G.carrier) • y)) (k.symm p.2 • c.symm p.1))
      (Set.range (id : Y.model × G.model → Y.model × G.model)) (c y, u) at h
  rw [one_smul, Set.range_id, contDiffWithinAt_univ] at h
  have hf : ContDiffAt ℂ ⊤ (Function.uncurry f) (c y, u) := h
  have hd : ContDiffAt ℂ 1 (fun z : Y.model => fderiv ℂ (f z) u) (c y) :=
    hf.fderiv (g := fun _ : Y.model => u) contDiffAt_const le_top
  have hdiff : DifferentiableAt ℂ (fun z : Y.model => fderiv ℂ (f z) u) (c y) :=
    hd.differentiableAt one_ne_zero
  have hchart : ContMDiffOn (MI Y) (MI Y) ⊤ c c.source := by
    apply contMDiffOn_chart
  apply hdiff.congr_of_eventuallyEq
  have ht : c y ∈ c.target := c.map_source (mem_chart_source Y.model y)
  filter_upwards [c.open_target.mem_nhds ht] with z hz
  have hc : MDifferentiableAt (MI Y) (MI Y) c ((1 : G.carrier) • c.symm z) := by
    rw [one_smul]
    have hc' : ContMDiffAt (MI Y) (MI Y) ⊤ c (c.symm z) :=
      hchart.contMDiffAt (c.open_source.mem_nhds (c.map_target hz))
    exact hc'.mdifferentiableAt (by simp)
  have ho : MDifferentiableAt (MI G) (MI Y)
      (fun t : G.carrier => t • c.symm z) 1 := orbit_hol A (c.symm z) 1
  have hco : MDifferentiableAt (MI G) (MI Y)
      (c ∘ (fun t : G.carrier => t • c.symm z)) (1 : G.carrier) :=
    hc.comp (1 : G.carrier) ho
  have hm := hco.hasMFDerivAt.2
  change HasFDerivWithinAt (f z) (_ : G.model →L[ℂ] Y.model)
      (Set.range (id : G.model → G.model)) u at hm
  rw [Set.range_id, hasFDerivWithinAt_univ] at hm
  have hder : fderiv ℂ (f z) u =
      td (MI G) (MI Y) (c ∘ (fun t : G.carrier => t • c.symm z)) 1 := by
    refine hm.fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hcomp : td (MI G) (MI Y) (c ∘ (fun t : G.carrier => t • c.symm z)) 1 =
      (td (MI Y) (MI Y) c ((1 : G.carrier) • c.symm z)).comp
        (rho G Y (c.symm z)) := by
    apply ContinuousLinearMap.ext
    intro v
    exact td_comp ho hc v
  rw [one_smul] at hcomp
  exact (hder.trans hcomp).symm

theorem lift_affine (a b : TLin B G) (y : Y.carrier) (v : B.model)
    (r t : ℂ) (hrt : r + t = 1) :
    lift B G Y (r • a + t • b) y v =
      r • lift B G Y a y v + t • lift B G Y b y v := by
  apply Prod.ext
  · change v = r • v + t • v
    rw [← add_smul, hrt, one_smul]
  · change -(rho G Y y (r • a v + t • b v)) =
      r • (-(rho G Y y (a v))) + t • (-(rho G Y y (b v)))
    rw [map_add, map_smul, map_smul, neg_add, smul_neg, smul_neg]

/-- The two independent derivatives of F_g give dg g⁻¹ and Ad_g.
    Subtracting the graph for a leaves a purely vertical vector. -/
theorem change_formula (P : PrincipalGeometry X B G) (A : HolomorphicAction G Y)
    (g : B.carrier → G.carrier) (s : B.carrier)
    (hg : MDifferentiableAt (MI B) (MI G) g s)
    (a b : TLin B G) (y : Y.carrier) (v : B.model) :
    td ((MI B).prod (MI Y)) ((MI B).prod (MI Y)) (changeMap B G Y g)
        (s, y) (lift B G Y b y v) - lift B G Y a (g s • y) v =
      (0, rho G Y (g s • y)
        (a v + rightLogDerivative (B := B) G g s v - adInv G (g s)⁻¹ (b v))) := by
  have hi : MDifferentiableAt (MI B) (MI B) (id : B.carrier → B.carrier) s :=
    mdifferentiableAt_id
  have h := imageMap_d (B := B) A (hi.prodMk hg) y v (-(rho G Y y (b v)))
  rw [td_pair hi hg, td_id] at h
  change td ((MI B).prod (MI Y)) ((MI B).prod (MI Y)) (changeMap B G Y g)
      (s, y) (lift B G Y b y v) =
      (v, td (MI G) (MI Y) (fun k : G.carrier => k • y) (g s)
        (td (MI B) (MI G) g s v) +
        td (MI Y) (MI Y) (fun z : Y.carrier => g s • z) y (-(rho G Y y (b v)))) at h
  rw [orbit_log P A, map_neg, rho_equivariant P A] at h
  rw [h]
  apply Prod.ext
  · exact sub_self v
  · change rho G Y (g s • y) (rightLogDerivative (B := B) G g s v) +
        -(rho G Y (g s • y) (adInv G (g s)⁻¹ (b v))) -
        (-(rho G Y (g s • y) (a v))) =
      rho G Y (g s • y)
        (a v + rightLogDerivative (B := B) G g s v - adInv G (g s)⁻¹ (b v))
    rw [map_sub, map_add, sub_neg_eq_add, add_comm _ (rho G Y (g s • y) (a v)),
      sub_eq_add_neg, add_assoc]

end ActionCalculus

section AssociatedQuotient

variable {X B G : ComplexManifold.{u}} [Group G.carrier]
  (P : PrincipalGeometry X B G) (Y : ComplexManifold.{u})
  [MulAction G.carrier Y.carrier]

/-- The balanced product relation identifies (p k,y) with (p,k y). -/
def balanced (p z : X.carrier × Y.carrier) : Prop :=
  ∃ k : G.carrier, z.1 = (P.right k).toFun p.1 ∧ p.2 = k • z.2

def bundleQ : X.carrier × Y.carrier → Quot (balanced P Y) :=
  Quot.mk (balanced P Y)

end AssociatedQuotient

section Local

variable {X B G : ComplexManifold.{u}} [Group G.carrier]
  {ι : Type w} {P : PrincipalGeometry X B G} (F : PrincipalAtlas P ι)

theorem domain_open : ∀ i : ι, IsOpen (F.U i : Set B.carrier) := by
  cases F
  assumption

/-- The holomorphic one-form condition in one principal atlas chart. -/
def FormHol (i : ι) (a : F.U i → TLin B G) : Prop :=
  ∀ s : B.carrier, s ∈ F.U i →
    DifferentiableAt ℂ (F.baseExpr i s a) ((chartAt B.model s) s)

/-- Transport the principal graph out of the section coordinates. -/
def principalLift (i : ι) (s : F.U i) (h : G.carrier) (a : TLin B G)
    (v : B.model) : X.model :=
  td ((MI B).prod (MI G)) (MI X) (F.point i) (s.val, h)
    (v, -(rightTangent G h (a v)))

theorem principalLift_chart (i : ι) (s : F.U i) (h : G.carrier)
    (a : TLin B G) (v : B.model) :
    F.dchart i (F.point i (s.val, h)) (principalLift F i s h a v) =
      (v, -(rightTangent G h (a v))) := by
  have hx : P.projection.toFun (F.point i (s.val, h)) ∈ F.U i := by
    rw [F.over i (s.val, h) s.property]
    exact s.property
  have e : F.chart i ∘ F.point i =ᶠ[𝓝 (s.val, h)] id := by
    have ht : Tendsto (Prod.fst : B.carrier × G.carrier → B.carrier)
        (𝓝 (s.val, h)) (𝓝 s.val) := continuous_fst.continuousAt
    have hu : ∀ᶠ q in 𝓝 (s.val, h), q.1 ∈ F.U i :=
      ht.eventually (show ∀ᶠ t in 𝓝 s.val, t ∈ F.U i from
        (domain_open F i).mem_nhds s.property)
    exact hu.mono fun q hq => Prod.ext (F.over i q hq) (F.fiberPoint i q hq)
  have m := td_comp (F.bwd i (s.val, h) s.property) (F.holChart i _ hx)
    (v, -(rightTangent G h (a v)))
  rw [td_congr ((MI B).prod (MI G)) ((MI B).prod (MI G)) e, td_id] at m
  exact m.symm

variable (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]

/-- The associated chart descends to the balanced quotient. The arbitrary
    value d totalizes the chart outside its open domain. The differential
    on the domain is independent of this value. -/
def coordinates (i : ι) (d : B.carrier × Y.carrier) :
    Quot (balanced P Y) → B.carrier × Y.carrier := by
  classical
  refine Quot.lift (fun p : X.carrier × Y.carrier =>
    if P.projection.toFun p.1 ∈ F.U i then imageMap B G Y (F.chart i) p else d) ?_
  intro p z hz
  obtain ⟨k, hk, hy⟩ := hz
  have he : P.projection.toFun z.1 = P.projection.toFun p.1 := by
    rw [hk, P.right_over]
  simp only [he]
  by_cases hp : P.projection.toFun p.1 ∈ F.U i
  · simp only [ite_eq_left hp]
    change (P.projection.toFun p.1, F.fiber i p.1 • p.2) =
      (P.projection.toFun z.1, F.fiber i z.1 • z.2)
    rw [hk, P.right_over, F.act i p.1 hp k, hy, mul_smul]
  · simp only [ite_eq_right hp]

theorem coordinates_on (i : ι) (d : B.carrier × Y.carrier)
    (p : X.carrier × Y.carrier) (hp : P.projection.toFun p.1 ∈ F.U i) :
    coordinates F Y i d (bundleQ P Y p) = imageMap B G Y (F.chart i) p := by
  classical
  change (if P.projection.toFun p.1 ∈ F.U i then
    imageMap B G Y (F.chart i) p else d) = _
  exact ite_eq_left hp

theorem coordinates_point (i : ι) (s : F.U i) (h : G.carrier)
    (y : Y.carrier) (d : B.carrier × Y.carrier) :
    coordinates F Y i d (bundleQ P Y (F.point i (s.val, h), y)) =
      (s.val, h • y) := by
  have hx : P.projection.toFun (F.point i (s.val, h)) ∈ F.U i := by
    rw [F.over i (s.val, h) s.property]
    exact s.property
  rw [coordinates_on F Y i d (F.point i (s.val, h), y) hx]
  change (P.projection.toFun (F.point i (s.val, h)),
    F.fiber i (F.point i (s.val, h)) • y) = _
  rw [F.over i (s.val, h) s.property, F.fiberPoint i (s.val, h) s.property]

/-- Differentiate the associated chart composed with q at the original
    point of P × Y, pairing the principal horizontal graph with zero. -/
theorem quotient_of_graph (A : HolomorphicAction G Y) (i : ι) (s : F.U i)
    (h : G.carrier) (y : Y.carrier) (d : B.carrier × Y.carrier)
    (a : TLin B G) (v : B.model) (u : X.model)
    (hu : F.dchart i (F.point i (s.val, h)) u = (v, -(rightTangent G h (a v)))) :
    td ((MI X).prod (MI Y)) ((MI B).prod (MI Y))
      (coordinates F Y i d ∘ bundleQ P Y) (F.point i (s.val, h), y) (u, 0) =
        lift B G Y a (h • y) v := by
  let x := F.point i (s.val, h)
  have hx : P.projection.toFun x ∈ F.U i := by
    change P.projection.toFun (F.point i (s.val, h)) ∈ F.U i
    rw [F.over i (s.val, h) s.property]
    exact s.property
  have hr := F.holChart i x hx
  have e : coordinates F Y i d ∘ bundleQ P Y =ᶠ[𝓝 (x, y)]
      imageMap B G Y (F.chart i) := by
    have hp : Tendsto (Prod.fst : X.carrier × Y.carrier → X.carrier)
        (𝓝 (x, y)) (𝓝 x) := continuous_fst.continuousAt
    have hc : Tendsto (F.chart i) (𝓝 x) (𝓝 (F.chart i x)) := hr.continuousAt
    have hb : Tendsto (Prod.fst : B.carrier × G.carrier → B.carrier)
        (𝓝 (F.chart i x)) (𝓝 (P.projection.toFun x)) := continuous_fst.continuousAt
    have ht : Tendsto (fun p : X.carrier × Y.carrier => P.projection.toFun p.1)
        (𝓝 (x, y)) (𝓝 (P.projection.toFun x)) := hb.comp (hc.comp hp)
    have hn : ∀ᶠ p in 𝓝 (x, y), P.projection.toFun p.1 ∈ F.U i :=
      ht.eventually (show ∀ᶠ t in 𝓝 (P.projection.toFun x), t ∈ F.U i from
        (domain_open F i).mem_nhds hx)
    exact hn.mono fun p hp' => coordinates_on F Y i d p hp'
  have hd : td (MI X) ((MI B).prod (MI G)) (F.chart i) x u =
      (v, -(rightTangent G h (a v))) := hu
  have hk : (F.chart i x).2 = h := F.fiberPoint i (s.val, h) s.property
  rw [td_congr ((MI X).prod (MI Y)) ((MI B).prod (MI Y)) e,
    imageMap_d (B := B) A hr, hd, hk]
  change (v, td (MI G) (MI Y) (fun k : G.carrier => k • y) h
      (-(rightTangent G h (a v))) +
      td (MI Y) (MI Y) (fun z : Y.carrier => h • z) y 0) =
    (v, -(rho G Y (h • y) (a v)))
  rw [map_zero, add_zero, map_neg, orbit_right P A]

/-- The vertical block of the lift in fixed base and fiber charts. Its
    horizontal block is the identity. The principal atlas expression
    includes the inverse base chart differential in the input covector. -/
def liftCoeff (i : ι) (a : F.U i → TLin B G) (s : B.carrier) (y : Y.carrier)
    (z : B.model × Y.model) : TLin B Y :=
  let c := chartAt Y.model y
  let t := c.symm z.2
  (td (MI Y) (MI Y) c t).comp
    ((ContinuousLinearMap.snd ℂ B.model Y.model).comp
      (lift B G Y (F.baseExpr i s a z.1) t))

theorem liftCoeff_hol (A : HolomorphicAction G Y) (i : ι)
    (a : F.U i → TLin B G) (ha : FormHol F i a) :
    ∀ s : B.carrier, s ∈ F.U i → ∀ y : Y.carrier,
      DifferentiableAt ℂ (liftCoeff F Y i a s y)
        ((chartAt B.model s) s, (chartAt Y.model y) y) := by
  intro s hs y
  have e : liftCoeff F Y i a s y = fun z : B.model × Y.model =>
      -((framedRho G Y y z.2).comp (F.baseExpr i s a z.1)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    let c := chartAt Y.model y
    let t := c.symm z.2
    change td (MI Y) (MI Y) c t (-(rho G Y t (F.baseExpr i s a z.1 v))) =
      -(td (MI Y) (MI Y) c t (rho G Y t (F.baseExpr i s a z.1 v)))
    rw [map_neg]
  rw [e]
  let p : B.model × Y.model := ((chartAt B.model s) s, (chartAt Y.model y) y)
  have hp₁ : DifferentiableAt ℂ (Prod.fst : B.model × Y.model → B.model) p :=
    differentiableAt_fst
  have hp₂ : DifferentiableAt ℂ (Prod.snd : B.model × Y.model → Y.model) p :=
    differentiableAt_snd
  have hr₀ : DifferentiableAt ℂ (framedRho G Y y) (Prod.snd p) :=
    framedRho_hol (G := G) (Y := Y) A y
  have hb₀ : DifferentiableAt ℂ (F.baseExpr i s a) (Prod.fst p) := ha s hs
  have hr : DifferentiableAt ℂ
      (fun z : B.model × Y.model => framedRho G Y y z.2) p := hr₀.comp p hp₂
  have hbase : DifferentiableAt ℂ
      (fun z : B.model × Y.model => F.baseExpr i s a z.1) p := hb₀.comp p hp₁
  exact (hr.clm_comp hbase).neg

/-- The local associated-lift lemma of Corollary 3.2. The first assertion
    computes the quotient differential for every local form and every h.
    The second specializes it to principal connections using the verified
    principal local-forms theorem. The remaining assertions establish
    holomorphic coefficients, affine dependence and the change-of-chart
    defect. Maps on U are represented by total functions whose required
    holomorphicity is restricted to the open domain U. -/
theorem quotientDifferentialAndChartChange (A : HolomorphicAction G Y)
    (i : ι) (a : F.U i → TLin B G) (ha : FormHol F i a) :
    (∀ (s : F.U i) (h : G.carrier) (y : Y.carrier) (v : B.model)
        (d : B.carrier × Y.carrier),
      F.point i (s.val, h) = (P.right h).toFun (F.sigma i s.val) ∧
      bundleQ P Y (F.point i (s.val, h), y) =
        bundleQ P Y (F.sigma i s.val, h • y) ∧
      coordinates F Y i d (bundleQ P Y (F.point i (s.val, h), y)) =
        (s.val, h • y) ∧
      F.dchart i (F.point i (s.val, h)) (principalLift F i s h (a s) v) =
        (v, -(rightTangent G h (a s v))) ∧
      td ((MI X).prod (MI Y)) ((MI B).prod (MI Y))
        (coordinates F Y i d ∘ bundleQ P Y) (F.point i (s.val, h), y)
        (principalLift F i s h (a s) v, 0) = lift B G Y (a s) (h • y) v) ∧
    (∀ (C : F.Connection) (s : F.U i) (h : G.carrier) (y : Y.carrier)
        (v : B.model) (d : B.carrier × Y.carrier),
      td ((MI X).prod (MI Y)) ((MI B).prod (MI Y))
        (coordinates F Y i d ∘ bundleQ P Y) (F.point i (s.val, h), y)
        (C.val (F.point i (s.val, h)) v, 0) =
          lift B G Y ((F.toForms C).val i s) (h • y) v) ∧
    (∀ s : B.carrier, s ∈ F.U i → ∀ y : Y.carrier,
      DifferentiableAt ℂ (liftCoeff F Y i a s y)
        ((chartAt B.model s) s, (chartAt Y.model y) y)) ∧
    (∀ b : F.U i → TLin B G, FormHol F i b →
      (∀ (r t : ℂ), r + t = 1 → ∀ (s : F.U i) (y : Y.carrier) (v : B.model),
        lift B G Y ((r • a + t • b) s) y v =
          r • lift B G Y (a s) y v + t • lift B G Y (b s) y v) ∧
      (∀ g : B.carrier → G.carrier,
        (∀ s : B.carrier, s ∈ F.U i → MDifferentiableAt (MI B) (MI G) g s) →
        ∀ (s : F.U i) (y : Y.carrier) (v : B.model),
          td ((MI B).prod (MI Y)) ((MI B).prod (MI Y)) (changeMap B G Y g)
            (s.val, y) (lift B G Y (b s) y v) -
            lift B G Y (a s) (g s.val • y) v =
          (0, rho G Y (g s.val • y)
            (a s v + rightLogDerivative (B := B) G g s.val v -
              adInv G (g s.val)⁻¹ (b s v))))) := by
  refine ⟨?_, ?_, liftCoeff_hol F Y A i a ha, ?_⟩
  · intro s h y v d
    have hp := (F.localFormsAndDescent.1 i s.val s.property).2.2 h
    have hd := principalLift_chart F i s h (a s) v
    refine ⟨hp, ?_, coordinates_point F Y i s h y d, hd,
      quotient_of_graph F Y A i s h y d (a s) v (principalLift F i s h (a s) v) hd⟩
    exact (Quot.sound (show balanced P Y (F.sigma i s.val, h • y)
      (F.point i (s.val, h), y) from ⟨h, hp, rfl⟩)).symm
  · intro C s h y v d
    exact quotient_of_graph F Y A i s h y d ((F.toForms C).val i s) v
      (C.val (F.point i (s.val, h)) v) (F.localFormsAndDescent.2.2.2.1 C i s h v)
  · intro b _
    constructor
    · intro r t hrt s y v
      exact lift_affine (B := B) (G := G) (Y := Y) (a s) (b s) y v r t hrt
    · intro g hg s y v
      exact change_formula P A g s.val (hg s.val s.property) (a s) (b s) y v

end Local

end NzLean.HolomorphicConnections.AssociatedLiftChartChange

end
