import NonlinearBKNMorphism.Algebra.LieTheory.CompactFormPolarRetraction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import NonlinearBKNMorphism.Algebra.LieTheory.CompactFormProductRetraction
import NonlinearBKNMorphism.Algebra.LieTheory.CentralCompactImaginaryReturn

noncomputable section
open Filter Topology Set
open scoped Manifold ContDiff ComplexConjugate
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
namespace ComplexFiberBundle.Algebra.LieGroups.CartanConjugation

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

section UnitaryReduction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] [SMulCommClass ℂ ℝ E]

    [SMulCommClass ℝ ℂ E] [FiniteDimensional ℝ (Op E)]

variable (H : Herm E)

/-- The squared Hilbert–Schmidt norm in a fixed orthonormal frame. -/
def cost (a : Op E) : ℝ :=
  ∑ i, (H.pair (H.dag a (H.standard.val i)) (H.dag a (H.standard.val i))).re

omit [FiniteDimensional ℝ E] [SMulCommClass ℝ ℂ E] in
theorem continuous_cost (ch : Continuous (fun p : E × E => H.pair p.1 p.2)) :
    Continuous (cost H) := by
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun x : Op E => H.dag x (H.standard.val i)) :=
    H.dag.continuous.clm_apply continuous_const
  exact Complex.continuous_re.comp (ch.comp (h.prodMk h))

theorem cost_pos {a : Op E} (ha : a ≠ 0) : 0 < cost H a := by
  apply Finset.sum_pos' (fun i _ => H.nonneg _)
  by_contra! h
  have e : H.dag a = 0 := by
    apply H.op_ext H.standard
    intro i
    by_contra hne
    exact (not_lt.mpr (h i (Finset.mem_univ i))) (H.pos _ hne)
  apply ha
  rw [← H.dag_dag a,e,map_zero]

theorem cost_scale (a : Op E) (r : ℝ) :
    cost H ((r : ℂ) • a) = r^2 * cost H a := by
  unfold cost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [H.dag_smul, Complex.conj_ofReal, smul_apply,
    H.smul, H.smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, pow_two, mul_assoc]

theorem compact_cost (ch : Continuous (fun p : E × E => H.pair p.1 p.2)) (r : ℝ) :
    IsCompact {a : Op E | cost H a ≤ r} := by
  let _ : ProperSpace (Op E) := FiniteDimensional.proper ℝ (Op E)
  have hcl : IsClosed {a : Op E | cost H a ≤ r} := isClosed_le (continuous_cost H ch) continuous_const
  by_cases h : (Metric.sphere (0 : Op E) 1).Nonempty
  · obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0 : Op E) 1).exists_isMinOn h
      (continuous_cost H ch).continuousOn
    have hu' : u ≠ 0 := by
      intro e
      rw [e,mem_sphere_zero_iff_norm,norm_zero] at hu
      exact zero_ne_one hu
    have hp := cost_pos H hu'
    refine (isCompact_closedBall (0 : Op E) (Real.sqrt (r / cost H u))).of_isClosed_subset hcl ?_
    intro a ha
    by_cases e : a = 0
    · rw [e]
      exact Metric.mem_closedBall_self (Real.sqrt_nonneg _)
    let b := ((‖a‖ : ℂ)⁻¹) • a
    have hb : b ∈ Metric.sphere (0 : Op E) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℂ) e)
    have he : (‖a‖ : ℂ) • b = a := smul_inv_smul₀
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr e)) a
    rw [Metric.mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hp]
    refine le_trans (mul_le_mul_of_nonneg_left (hm hb) (sq_nonneg ‖a‖)) ?_
    rw [← cost_scale,he]
    exact ha
  · apply isCompact_singleton.of_isClosed_subset hcl
    intro a _
    change a = 0
    by_contra e
    exact h ⟨_,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℂ) e)⟩

/-- Choose a minimizer of the worst cost on a compact left orbit. -/
theorem minimize (ch : Continuous (fun p : E × E => H.pair p.1 p.2))
    {A K : Set (Op E)} (hA : IsClosed A) (h1 : (1 : Op E) ∈ A)
    (hK : IsCompact K) (hk1 : (1 : Op E) ∈ K) :
    ∃ a ∈ A, ∃ r : ℝ, (∀ k ∈ K, cost H (k*a) ≤ r) ∧
      ∀ b ∈ A, ∃ k ∈ K, r ≤ cost H (k*b) := by
  let f (a k : Op E) := cost H (k*a)
  let g (a : Op E) := sSup (f a '' K)
  have cf : Continuous (Function.uncurry f) :=
    (continuous_cost H ch).comp (continuous_snd.mul continuous_fst)
  have cg : Continuous g := hK.continuous_sSup cf
  have cf' (a : Op E) : Continuous (f a) :=
    (continuous_cost H ch).comp (continuous_id.mul continuous_const)
  have ub (a k : Op E) (hk : k ∈ K) : cost H (k*a) ≤ g a :=
    le_csSup (hK.bddAbove_image (cf' a).continuousOn) ⟨k,hk,rfl⟩
  have le (a : Op E) : cost H a ≤ g a := by simpa only [one_mul] using ub a 1 hk1
  obtain ⟨a,ha,hm⟩ := ((compact_cost H ch (g 1)).inter_right hA).exists_isMinOn
    (show ({a : Op E | cost H a ≤ g 1} ∩ A).Nonempty from ⟨1,le 1,h1⟩) cg.continuousOn
  refine ⟨a,ha.2,g a,ub a,?_⟩
  intro b hb
  obtain ⟨k,hk,hmax⟩ := hK.exists_isMaxOn ⟨1,hk1⟩ (cf' b).continuousOn
  refine ⟨k,hk,le_trans ?_ (show g b ≤ f b k from ?_)⟩
  · by_cases h : cost H b ≤ g 1
    · exact hm ⟨h,hb⟩
    · exact le_trans (hm ⟨le 1,h1⟩) ((le_of_not_ge h).trans (le b))
  · apply csSup_le (show (f b '' K).Nonempty from ⟨f b 1,1,hk1,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    exact hmax hx

/-- An exact strict-convexity remainder. Here R is the positive
fourth root of d d* and P its square. -/
theorem midpoint (a d R P : Op E)
    (hR : H.dag R = R) (hP : H.dag P = P) (hr : R * R = P)
    (hp : P * P = d * H.dag d) :
    cost H a + cost H (a*d) - 2 * cost H (a*R) = cost H (a*(P-1)) := by
  have point (x : E) :
      (H.pair x x).re + (H.pair (H.dag d x) (H.dag d x)).re -
        2 * (H.pair (R x) (R x)).re = (H.pair (P x - x) (P x - x)).re := by
    have h1 : H.pair (P x) (P x) = H.pair (H.dag d x) (H.dag d x) := by
      rw [H.dag_left, H.dag_right P,hP]
      exact congrArg (H.pair x) (DFunLike.congr_fun hp x)
    have h2 : H.pair (P x) x = H.pair (R x) (R x) := by
      rw [← hr]
      change H.pair (R (R x)) x = _
      rw [H.dag_right R, hR]
    have h3 : H.pair x (P x) = H.pair (R x) (R x) := by
      rw [← h2,H.dag_right P,hP]
    rw [H.sub_left, H.sub_right, H.sub_right, h1, h2, h3]
    simp only [Complex.sub_re]
    ring
  unfold cost
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [H.dag_mul, H.dag_mul, H.dag_mul, map_sub, H.dag_one,hP,hR]
  exact point (H.dag a (H.standard.val i))

variable {B : E →L[ℂ] Op E} {U : Submodule ℝ E}

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [SMulCommClass ℂ ℝ E] [SMulCommClass ℝ ℂ E] [FiniteDimensional ℝ (Op E)] in
private theorem aut_of_component {a : Op E} (ha : a ∈ identityAut B) :
    a ∈ automorphisms B := by
  obtain ⟨_,_,sub,_,mem⟩ := ha
  exact sub mem

theorem closedComponent (d : RealForm B U) : IsClosed (identityAut B) := by
  let A := automorphisms B
  let I := connectedComponentIn A (1 : Op E)
  have idA : (1 : Op E) ∈ A := ⟨fun _ _ => rfl,1,fun _ _ => rfl,one_mul _,one_mul _⟩
  have ie : identityAut B = I := by
    ext a
    constructor
    · rintro ⟨C,hC,sub,h1,h⟩
      exact hC.subset_connectedComponentIn h1 sub h
    · exact fun h => ⟨I,isPreconnected_connectedComponentIn,connectedComponentIn_subset A _,
        mem_connectedComponentIn idA,h⟩
  have s : I ⊆ A := connectedComponentIn_subset _ _
  let inv (a : Op E) (x : E) := d.sigma (d.metric.dag a (d.sigma x))
  have cinv (x : E) : Continuous (fun a : Op E => inv a x) :=
    d.sigma.continuous.comp (d.metric.dag.continuous.clm_apply continuous_const)
  have li (a : Op E) (ha : a ∈ I) (x : E) : a (inv a x) = x := by
    obtain ⟨h,b,_,hab,hba⟩ := s ha
    unfold inv
    rw [d.adjoint_formula a b h hab hba, d.sigma_invol, d.sigma_invol]
    exact DFunLike.congr_fun hab x
  have sub : closure I ⊆ A := by
    intro a ha
    have pres : Preserves B a := by
      intro x y
      have hcl : IsClosed {u : Op E | u (B x y) = B (u x) (u y)} :=
        isClosed_eq (continuous_id.clm_apply continuous_const)
          ((B.continuous.comp (continuous_id.clm_apply continuous_const)).clm_apply
            (continuous_id.clm_apply continuous_const))
      exact closure_minimal (fun u hu => (s hu).1 x y) hcl ha
    have sur : Function.Surjective a := by
      intro x
      have cl : IsClosed {u : Op E | u (inv u x) = x} :=
        isClosed_eq (continuous_id.clm_apply (cinv x)) continuous_const
      exact ⟨inv a x,closure_minimal (fun u hu => li u hu x) cl ha⟩
    have inj : Function.Injective a := (show Function.Injective a.toLinearMap ↔ Function.Surjective a.toLinearMap from
      LinearMap.injective_iff_surjective).mpr sur
    let e := LinearEquiv.ofBijective a.toLinearMap ⟨inj,sur⟩
    let b := e.symm.toLinearMap.toContinuousLinearMap
    have ab (x : E) : a (b x) = x := e.apply_symm_apply x
    have ba (x : E) : b (a x) = x := e.symm_apply_apply x
    refine ⟨pres,b,?_,ContinuousLinearMap.ext ab,ContinuousLinearMap.ext ba⟩
    intro x y
    apply inj
    rw [pres (b x) (b y),ab,ab,ab]
  rw [ie]
  apply isClosed_of_closure_subset
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn idA)) sub

section Basic
omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [SMulCommClass ℂ ℝ E] [SMulCommClass ℝ ℂ E] [FiniteDimensional ℝ (Op E)]

private theorem pres_mul {a b : Op E} (ha : Preserves B a) (hb : Preserves B b) :
    Preserves B (a*b) := by
  intro x y
  change a (b (B x y)) = B (a (b x)) (a (b y))
  rw [hb x y,ha (b x) (b y)]

private theorem aut_mul {a b : Op E} (ha : a ∈ automorphisms B) (hb : b ∈ automorphisms B) :
    a*b ∈ automorphisms B := by
  obtain ⟨pa,u,pu,hau,hua⟩ := ha
  obtain ⟨pb,v,pv,hbv,hvb⟩ := hb
  refine ⟨pres_mul pa pb, v*u,pres_mul pv pu, ?_, ?_⟩
  · rw [mul_assoc,← mul_assoc b,hbv,one_mul,hau]
  · rw [mul_assoc,← mul_assoc u,hua,one_mul,hvb]

private theorem aut_injective {a : Op E} (ha : a ∈ automorphisms B) :
    Function.Injective a := by
  obtain ⟨_,u,_,_,hua⟩ := ha
  have h : Function.LeftInverse u a := fun x => DFunLike.congr_fun hua x
  exact h.injective

private theorem aut_cancel {a b c : Op E} (ha : a ∈ automorphisms B)
    (e : a*b = a*c) : b = c := by
  apply ContinuousLinearMap.ext
  intro x
  exact aut_injective ha (DFunLike.congr_fun e x)

end Basic

/-- Geodesic motion from a to a(d d*)^t stays in the identity component. -/
theorem move (u : RealForm B U) {a d : Op E} (ha : a ∈ identityAut B)
    (hd : d ∈ automorphisms B) (t : ℝ) :
    a * u.metric.power (u.metric.dag d) t ∈ identityAut B := by
  let H := u.metric
  let p := H.dag d
  have hi : Function.Injective p := by
    obtain ⟨_,s,_,hds,hsd⟩ := hd
    have h : H.dag s * p = 1 := by
      unfold p
      rw [← H.dag_mul,hds,H.dag_one]
    exact (show Function.LeftInverse (H.dag s) p from
      fun x => DFunLike.congr_fun h x).injective
  have hp : Preserves B (H.gram p) := by
    unfold Herm.gram p
    rw [H.dag_dag]
    exact pres_mul hd.1 (u.adjoint_preserves _ hd)
  have hm (s : ℝ) : H.power p s ∈ automorphisms B := by
    refine ⟨H.power_preserves B p hi hp s,H.power p (-s),
      H.power_preserves B p hi hp (-s),?_,?_⟩
    · rw [H.power_mul p hi,add_neg_cancel,H.power_zero]
    · rw [H.power_mul p hi,neg_add_cancel,H.power_zero]
  let f (s : ℝ) := a * H.power p s
  have cf : Continuous f := continuous_const.mul
    (H.power_continuous u.metric_continuous (fun _ : ℝ => p) continuous_const
      (fun _ => hi) id continuous_id)
  have au := aut_of_component ha
  obtain ⟨C,hC,sub,h1,h⟩ := ha
  refine ⟨C ∪ Set.range f, hC.union a h ?_ (isPreconnected_range cf),
    union_subset sub ?_,Or.inl h1,Or.inr ⟨t,rfl⟩⟩
  · exact ⟨0,by simp only [f,H.power_zero,mul_one]⟩
  · rintro _ ⟨s,rfl⟩
    exact aut_mul au (hm s)

/-- For any compact subgroup K of the connected automorphism group of
a complex Lie algebra with a compact real form, a conjugation in that same
component takes K into the unitary subgroup of the Killing metric. -/
theorem compactConjugation (u : RealForm B U)
    (K : Set (Op E)) (hK : IsCompact K) (h1 : (1 : Op E) ∈ K)
    (hm : ∀ k ∈ K, ∀ l ∈ K, k * l ∈ K) (ha : K ⊆ identityAut B) :
    ∃ a ∈ identityAut B, ∃ b : Op E, a*b = 1 ∧ b*a = 1 ∧
      ∀ k ∈ K, u.metric.gram (b*k*a) = 1 := by
  let H := u.metric
  obtain ⟨a,hia,r,ub,lb⟩ := minimize H u.metric_continuous (closedComponent u) (ha h1) hK h1
  have ha' := aut_of_component hia
  obtain ⟨pa,b,pb,hab,hba⟩ := aut_of_component hia
  have hb : b ∈ automorphisms B := ⟨pb,a,pa,hba,hab⟩
  refine ⟨a,hia,b,hab,hba,?_⟩
  intro k hk
  let d := b*k*a
  have hd : d ∈ automorphisms B := aut_mul (aut_mul hb (aut_of_component (ha hk))) ha'
  let p := H.dag d
  have hi : Function.Injective p := by
    obtain ⟨_,s,_,hds,_⟩ := hd
    have h : H.dag s * p = 1 := by
      unfold p
      rw [← H.dag_mul,hds,H.dag_one]
    exact (show Function.LeftInverse (H.dag s) p from
      fun x => DFunLike.congr_fun h x).injective
  let R := H.power p (1/4)
  let P := H.power p (1/2)
  have hr : R * R = P := by
    unfold P R
    rw [H.power_mul p hi,show (1:ℝ)/4+1/4=1/2 by norm_num]
  have hp : P * P = d * H.dag d := by
    unfold P
    rw [H.power_mul p hi,add_halves,H.power_one]
    unfold Herm.gram p
    rw [H.dag_dag]
  have hP : P = 1 := by
    by_contra ne
    obtain ⟨l,hl,h⟩ := lb (a*R) (move u hia hd (1/4))
    have hla : l*a ∈ automorphisms B := aut_mul (aut_of_component (ha hl)) ha'
    have hn : (l*a)*(P-1) ≠ 0 := by
      intro hz
      exact ne (sub_eq_zero.mp (aut_cancel hla (hz.trans (mul_zero _).symm)))
    have pos := cost_pos H hn
    have eq := midpoint H (l*a) d R P (H.power_self _ _) (H.power_self _ _) hr hp
    have ht : (l*a)*d = (l*k)*a := by
      unfold d
      rw [← mul_assoc,← mul_assoc,mul_assoc l a,hab,mul_one]
    rw [ht, mul_assoc l a R] at eq
    linarith [ub l hl,ub (l*k) (hm l hl k hk)]
  rw [hP, one_mul] at hp
  change H.dag d * d = 1
  apply aut_cancel hd
  rw [← mul_assoc, ← hp, one_mul, mul_one]


end UnitaryReduction
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn


section CompactLift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsTopologicalGroup G]

open scoped Pointwise

/-- Compact kernel and local sections suffice. No cardinality estimate
on the kernel is required. -/
theorem compactPreimage (F : G →* Op E)
    {A : Set (Op E)} (im : Set.range F = A) (sheets : CoveringSheets F A)
    (ker : IsCompact {g : G | F g = 1})
    {K : Set (Op E)} (hk : IsCompact K) (sub : K ⊆ A) :
    IsCompact (F ⁻¹' K) := by
  let P (t : Set (Op E)) := ∃ C : Set G, IsCompact C ∧ (F ⁻¹' t) ⊆ C
  suffices P K by
    obtain ⟨C,hC,h⟩ := this
    exact hC.of_isClosed_subset (hk.isClosed.preimage sheets.1) h
  refine hk.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨∅,isCompact_empty,by simp⟩
  · rintro s t hst ⟨C,hC,h⟩
    exact ⟨C,hC,(preimage_mono hst).trans h⟩
  · rintro s t ⟨C,hC,h⟩ ⟨D,hD,g⟩
    exact ⟨C ∪ D,hC.union hD,union_subset_union h g⟩
  · intro a ha
    obtain ⟨g,hg⟩ : a ∈ Set.range F := im.symm ▸ sub ha
    obtain ⟨W,hw,haw,U,σ,sec,_⟩ := sheets.2 a (sub ha)
    obtain ⟨_,_,hσ,_,_,inv⟩ := sec g hg
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hw.mem_nhds haw)
    let t := K ∩ Metric.closedBall a r
    have ht : IsCompact t := hk.inter_right Metric.isClosed_closedBall
    have tc : t ⊆ W ∩ A := fun x hx => ⟨hb hx.2,sub hx.1⟩
    refine ⟨t,inter_mem_nhdsWithin K (Metric.closedBall_mem_nhds _ hr),
      _,(ht.image_of_continuousOn (hσ.mono tc)).mul ker,?_⟩
    intro x hx
    let y := σ g (F x)
    refine ⟨y,⟨F x,hx,rfl⟩,y⁻¹ * x, ?_, mul_inv_cancel_left y x⟩
    have e : F y = F x := (inv _ (tc hx)).2
    change F (y⁻¹*x) = 1
    rw [map_mul,← e,← map_mul,inv_mul_cancel,map_one]

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] [SMulCommClass ℂ ℝ E]
    [SMulCommClass ℝ ℂ E] [FiniteDimensional ℝ (Op E)]
    {B : E →L[ℂ] Op E} {U : Submodule ℝ E}

theorem compactUnitary (u : RealForm B U) : IsCompact (unitaryPart B u.metric) := by
  let H := u.metric
  have hcl : IsClosed (unitaryPart B H) :=
    (closedComponent u).inter (isClosed_eq (H.dag.continuous.mul continuous_id) continuous_const)
  refine (compact_cost H u.metric_continuous (cost H 1)).of_isClosed_subset hcl ?_
  intro a ha
  obtain ⟨ha,h⟩ := ha
  have e : a * H.dag a = 1 := by
    obtain ⟨C,_,s,_,hC⟩ := ha
    obtain ⟨_,b,_,hab,hba⟩ := s hC
    have hb : H.dag a = b := by
      calc
        H.dag a = H.dag a * (a*b) := by rw [hab,mul_one]
        _ = b := by rw [← mul_assoc,show H.dag a * a = 1 from h,one_mul]
    rw [hb,hab]
  change cost H a ≤ cost H 1
  apply le_of_eq
  unfold cost
  apply Finset.sum_congr rfl
  intro i _
  rw [H.dag_one,H.dag_left]
  change (H.pair _ ((a * H.dag a) _)).re = _
  rw [e]
  rfl

def unitaryPreimage (H : Herm E) (F : G →* Op E) : Subgroup G where
  carrier := {x | H.dag (F x) * F x = 1}
  one_mem' := by change H.dag (F 1) * F 1 = 1; rw [map_one,H.dag_one,one_mul]
  mul_mem' := by
    intro x y hx hy
    change H.dag (F (x*y)) * F (x*y) = 1
    rw [map_mul,H.dag_mul,mul_assoc,← mul_assoc (H.dag (F x)),
      show H.dag (F x) * F x = 1 from hx,one_mul]
    exact hy
  inv_mem' := by
    intro x hx
    have e : H.dag (F x) = F x⁻¹ := by
      calc
        H.dag (F x) = H.dag (F x) * (F x * F x⁻¹) := by
          rw [← map_mul,mul_inv_cancel,map_one,mul_one]
        _ = F x⁻¹ := by rw [← mul_assoc,show H.dag (F x) * F x = 1 from hx,one_mul]
    change H.dag (F x⁻¹) * F x⁻¹ = 1
    rw [← e,H.dag_dag,e,← map_mul,mul_inv_cancel,map_one]

theorem conjugateMaximal (u : RealForm B U) (F : G →* Op E)
    (im : Set.range F = identityAut B) (sheets : CoveringSheets F (identityAut B))
    (ker : IsCompact {g : G | F g = 1}) (L : Subgroup G) (hL : IsMaximalCompact L) :
    ∃ g : G, ∀ x : G, x ∈ L ↔ u.metric.gram (F (g⁻¹*x*g)) = 1 := by
  let K := F '' (L : Set G)
  have hk : IsCompact K := hL.1.image sheets.1
  have one : (1 : Op E) ∈ K := ⟨1,L.one_mem,map_one F⟩
  have km : ∀ k ∈ K, ∀ l ∈ K, k*l ∈ K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,L.mul_mem hx hy,map_mul F x y⟩
  have ka : K ⊆ identityAut B := im ▸ Set.image_subset_range _ _
  obtain ⟨a,ha,b,hab,hba,hk'⟩ := compactConjugation u K hk one km ka
  obtain ⟨g,hg⟩ : a ∈ Set.range F := im.symm ▸ ha
  have hi : F g⁻¹ = b := by
    calc
      F g⁻¹ = F g⁻¹ * (a*b) := by rw [hab,mul_one]
      _ = b := by rw [← mul_assoc,← hg,← map_mul,inv_mul_cancel,map_one,one_mul]
  let P := unitaryPreimage u.metric F
  have hc : IsCompact (P : Set G) := by
    have e : (P : Set G) = F ⁻¹' unitaryPart B u.metric := by
      ext x
      exact ⟨fun hx => ⟨im ▸ Set.mem_range_self x,hx⟩,fun hx => hx.2⟩
    rw [e]
    exact compactPreimage F im sheets ker (compactUnitary u) fun x hx => hx.1
  let D := P.comap (MulAut.conj g⁻¹).toMonoidHom
  have cd : IsCompact (D : Set G) := by
    have e : (D : Set G) = (fun x : G => g*x*g⁻¹) '' (P : Set G) := by
      ext x
      change (g⁻¹*x*(g⁻¹)⁻¹ ∈ P) ↔ _
      rw [inv_inv]
      constructor
      · intro hx
        exact ⟨_,hx,by change g*(g⁻¹*x*g)*g⁻¹ = x; rw [← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]⟩
      · rintro ⟨y,hy,rfl⟩
        rwa [← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
    rw [e]
    exact hc.image ((continuous_const.mul continuous_id).mul continuous_const)
  have inc : L ≤ D := by
    intro x hx
    change u.metric.gram (F (g⁻¹*x*(g⁻¹)⁻¹)) = 1
    rw [inv_inv,map_mul,map_mul,hi,hg]
    exact hk' (F x) ⟨x,hx,rfl⟩
  refine ⟨g,fun x => ?_⟩
  have eq : L = D := le_antisymm inc (hL.2 D cd inc)
  rw [eq]
  change u.metric.gram (F (g⁻¹*x*(g⁻¹)⁻¹)) = 1 ↔ _
  rw [inv_inv]

end CompactLift


/-- The conjugating automorphism is lifted through the actual adjoint
covering. The center is compact because it lies in the compact subgroup
realizing the chosen real form. -/
theorem semisimpleMaximalCompact (G : ComplexManifold) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
    (ss : SemisimpleAtIdentity G) (L : Subgroup G.carrier) (hL : IsMaximalCompact L) :
    letI : NormedSpace ℝ G.model := NormedSpace.restrictScalars ℝ ℂ G.model
    letI : IsScalarTower ℝ ℂ G.model := ⟨fun r z x => by
      rw [Complex.real_smul]
      exact mul_smul (r : ℂ) z x⟩
    letI : SMulCommClass ℝ ℂ G.model := ⟨fun r z x => smul_comm (r : ℂ) z x⟩
    letI : SMulCommClass ℂ ℝ G.model := ⟨fun z r x => smul_comm z (r : ℂ) x⟩
    letI : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
    letI : FiniteDimensional ℝ (Op G.model) := FiniteDimensional.trans ℝ ℂ (Op G.model)
    ∃ (F : G.carrier →* Op G.model) (B : G.model →L[ℂ] Op G.model),
      (∀ g, F g = chartD G.model G.model (fun y => MulAut.conj g y) 1) ∧
      MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ, Op G.model) F ∧
      chartD G.model (Op G.model) F 1 = B ∧
      (∀ x y, B (B x y) = B x * B y - B y * B x) ∧
      ∃ (U : Submodule ℝ G.model) (u : RealForm B U) (g : G.carrier),
        ∀ x : G.carrier, x ∈ L ↔ u.metric.gram (F (g⁻¹*x*g)) = 1 := by
  let _ : IsTopologicalGroup G.carrier := {
    continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,G.model)) (n := ⊤)).continuous
    continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,G.model)) (n := ⊤)).continuous }
  let _ : LieGroup 𝓘(ℂ,G.model) ∞ G.carrier := inferInstance
  let _ : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ G.model
  let _ : NormedSpace ℝ G.model := NormedSpace.restrictScalars ℝ ℂ G.model
  let _ : IsScalarTower ℝ ℂ G.model := ⟨fun r z x => by
    rw [Complex.real_smul]
    exact mul_smul (r : ℂ) z x⟩
  let _ : SMulCommClass ℝ ℂ G.model := ⟨fun r z x => smul_comm (r : ℂ) z x⟩
  let _ : SMulCommClass ℂ ℝ G.model := ⟨fun z r x => smul_comm z (r : ℂ) x⟩
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  let _ : FiniteDimensional ℝ (Op G.model) := FiniteDimensional.trans ℝ ℂ (Op G.model)
  obtain ⟨F,B,hF,hB,hf,hd,hr,_,hs,hcenter,_,_,_,hcomm⟩ := adjointCovering G ss
  obtain ⟨B',hB',hex,_⟩ := CompactIntegration.compactFormProductRetraction G ss
  have beq : B' = B := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact (hB' x y).trans (hB x y).symm
  subst B'
  obtain ⟨U,P,u,real⟩ := hex
  have hc : IsCompact (P : Set G.carrier) := isCompact_iff_compactSpace.mpr real.1
  have hk : IsCompact {g : G.carrier | F g = 1} :=
    hc.of_isClosed_subset (isClosed_eq hs.1 continuous_const)
      (fun x hx => real.2.2.2.1 ((hcenter x).mp hx))
  obtain ⟨g,hg⟩ := conjugateMaximal u F hr hs hk L hL
  exact ⟨F,B,hF,hf,hd,hcomm,U,u,g,hg⟩

end ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
end
