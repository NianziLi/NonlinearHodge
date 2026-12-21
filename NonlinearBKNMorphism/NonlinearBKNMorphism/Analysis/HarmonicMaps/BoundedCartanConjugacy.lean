import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanInterpolation

/-! The limiting ray in the bounded-displacement argument of Theorem 5.16.
Adjoint interpolation controls the semisimple directions. A central
translation has stable length equal to its radial length, which rules out
escape in the remaining directions on a single conjugacy class. -/

noncomputable section
open Filter Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Cartan.Gauge

variable {G : Type*} {E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : ExpChart G E} {K : Subgroup G} {h : TangentMetric c K V}
    (D : Gauge c K h)
include D

theorem escape {ι : Type*} (u : ι → G) (unb : ¬ ∃ R : ℝ, ∀ i, D.F (u i) ≤ R) :
    ∃ (j : ℕ → ι) (r : ℕ → ℝ) (X : ℕ → E) (A : E),
      A ∈ pSpace c K ∧ ‖h.q A‖ = 1 ∧ Tendsto X atTop (𝓝 A) ∧ Tendsto r atTop atTop ∧
      ∀ n, 0 < r n ∧ X n ∈ pSpace c K ∧ ‖h.q (X n)‖ = 1 ∧ D.F (u (j n)) = r n ∧
        ∃ k ∈ K, u (j n) = c.exp (r n • X n) * k := by
  have big (n : ℕ) : ∃ i, (n : ℝ) + 1 < D.F (u i) := by
    by_contra! e
    exact unb ⟨_,e⟩
  choose j hj using big
  let r := fun n => D.F (u (j n))
  have pos (n : ℕ) : 0 < r n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    change 0 < D.F (u (j n))
    linarith [hj n]
  have tr : Tendsto r atTop atTop := by
    have tc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    apply tendsto_atTop.2
    intro b
    filter_upwards [tc.eventually (eventually_ge_atTop b)] with n hn
    change b ≤ (n : ℝ) at hn
    change b ≤ D.F (u (j n))
    linarith [hj n]
  have ex (n : ℕ) : ∃ x ∈ pSpace c K, ‖h.q x‖ = 1 ∧
      ∃ k ∈ K, u (j n) = c.exp (r n • x) * k := by
    obtain ⟨x,hx,k,hk,e⟩ := D.polar (u (j n))
    have er : ‖h.q x‖ = r n := by
      change ‖h.q x‖ = D.F (u (j n))
      rw [e,D.rightK _ hk,D.radial _ hx]
    refine ⟨(r n)⁻¹ • x,pScale hx _,?_,k,hk,?_⟩
    · rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pos n)).le,
        er,inv_mul_cancel₀ (pos n).ne']
    · rw [smul_smul,mul_inv_cancel₀ (pos n).ne',one_smul,e]
  choose X hX using ex
  have m (n : ℕ) : X n ∈ pBall h 1 := ⟨(hX n).1,(hX n).2.1.le⟩
  obtain ⟨A,hA,φ,hφ,lim⟩ := (D.ballCompact 1).tendsto_subseq m
  have hnorm : ‖h.q A‖ = 1 := by
    apply tendsto_nhds_unique ((h.q.continuous.tendsto A).comp lim).norm
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hX (φ n)).2.1).symm)
  refine ⟨j ∘ φ,r ∘ φ,X ∘ φ,A,hA.1,hnorm,lim,tr.comp hφ.tendsto_atTop,?_⟩
  intro n
  exact ⟨pos _,(hX _).1,(hX _).2.1,rfl,(hX _).2.2⟩

/-- A bounded two-sided Cartan adjoint flow has only weight zero. -/
theorem centralRay (A : E) (hA : A ∈ pSpace c K) (C : ℝ)
    (bound : ∀ s : ℝ, Controls h C (c.exp (s • A))) :
    ∀ (s : ℝ) (g : G), Commute (c.exp (s • A)) g := by
  obtain ⟨full,_,_,flow⟩ := realWeightDecomposition c K D.compactK A hA
  have all (s : ℝ) (x : E) : c.Ad (c.exp (s • A)) x = x := by
    let L : E →ₗ[ℂ] E := (c.Ad (c.exp (s • A))).toLinearMap - LinearMap.id
    have ker : ⊤ ≤ LinearMap.ker L := by
      rw [← full]
      refine iSup_le ?_
      intro r v hv
      rw [LinearMap.mem_ker]
      change c.Ad (c.exp (s • A)) v - v = 0
      rw [flow s r v hv,sub_eq_zero]
      by_cases hz : v = 0
      · rw [hz,smul_zero]
      have hr : r = 0 := by
        by_contra ne
        let t := (|C|+1) / r
        have ht : t*r = |C|+1 := div_mul_cancel₀ _ ne
        have b := bound t v
        rw [flow t r v hv,quadScale,ht] at b
        have large : C < Real.exp (|C|+1)^2 := by
          have a := Real.add_one_le_exp (|C|+1)
          have d := le_abs_self C
          have n := abs_nonneg C
          nlinarith [sq_nonneg (Real.exp (|C|+1)-1)]
        exact (not_lt_of_ge b) (mul_lt_mul_of_pos_right large (quadPos h D.direct hz))
      rw [hr,mul_zero,Real.exp_zero,one_smul]
    have htop : x ∈ (⊤ : Submodule ℂ E) := by simp
    have e : L x = 0 := LinearMap.mem_ker.mp (ker htop)
    change c.Ad (c.exp (s • A)) x - x = 0 at e
    exact sub_eq_zero.mp e
  intro s g
  let a := c.exp (s • A)
  refine generate (fun b : G => Commute a b) (Commute.one_right a) ?_ g
  filter_upwards [c.exp.open_target.mem_nhds (oneTarget c)] with b hb
  intro u hu
  have e := expAd c a (c.exp.symm b)
  change c.exp (c.Ad (c.exp (s • A)) (c.exp.symm b)) = a * c.exp (c.exp.symm b) * a⁻¹ at e
  rw [all, c.exp.right_inv hb] at e
  have ab : Commute a b := by
    change a*b = b*a
    calc
      a*b = (a*b*a⁻¹)*a := by group
      _ = b*a := by rw [← e]
  exact ab.mul_right hu

/-- Stable length is unchanged by conjugation. Applied to a central
translation times a conjugate, this bounds the translation by the two
ordinary displacements. -/
theorem stable (A : E) (hA : A ∈ pSpace c K)
    (cent : ∀ b : G, Commute (c.exp A) b) (u g : G) :
    ‖h.q A‖ ≤ D.F g + D.F (c.exp A * (u⁻¹*g*u)) := by
  let w := u⁻¹*g*u
  have weak (n : ℕ) : D.F (w^n) ≤ 2*D.F u + (n : ℝ)*D.F g := by
    have ew : w^n = u⁻¹*g^n*u := by simpa only [w,inv_inv] using conjPower u⁻¹ g n
    rw [ew]
    have a := D.subadd u⁻¹ (g^n)
    rw [D.inv] at a
    linarith [D.subadd (u⁻¹*g^n) u,D.powerBound g n]
  have est (n : ℕ) : (n : ℝ) * ‖h.q A‖ ≤
      (n : ℝ) * D.F (c.exp A*w) + (2*D.F u + (n : ℝ)*D.F g) := by
    have e : (c.exp A*w)^n * (w^n)⁻¹ = c.exp ((n : ℝ) • A) := by
      rw [(cent w).mul_pow, mul_assoc, mul_inv_cancel, mul_one, expNat c]
    have b := D.subadd ((c.exp A*w)^n) (w^n)⁻¹
    rw [e,D.along A hA,abs_of_nonneg (Nat.cast_nonneg n),D.inv] at b
    exact b.trans (add_le_add (D.powerBound _ _) (weak n))
  change ‖h.q A‖ ≤ D.F g + D.F (c.exp A*w)
  by_contra! hn
  have hp : 0 < ‖h.q A‖ - (D.F g + D.F (c.exp A*w)) := sub_pos.mpr hn
  obtain ⟨n,hbig⟩ := exists_nat_gt (2*D.F u / (‖h.q A‖ - (D.F g + D.F (c.exp A*w))))
  have b := (div_lt_iff₀ hp).mp hbig
  linarith [est n]

/-- A family in one conjugacy class whose adjoints and inverse adjoints
are bounded cannot escape in G/K. -/
theorem boundOrbit {ι : Type*} (g : G) (w : ι → G)
    (conj : ∀ i, ∃ u : G, w i = u⁻¹*g*u) (C : ℝ) (idC : Controls h C 1)
    (cp : ∀ i, Controls h C (w i)) (cm : ∀ i, Controls h C (w i)⁻¹) :
    ∃ R : ℝ, ∀ i, D.F (w i) ≤ R := by
  by_contra hu
  obtain ⟨j,r,X,A,hA,ha,tx,tr,hx⟩ := D.escape w hu
  have xp (n) : X n ∈ pSpace c K := (hx n).2.1
  have plus (n : ℕ) : Controls h C (c.exp (r n • X n)) := by
    obtain ⟨k,hk,e⟩ := (hx n).2.2.2.2
    intro v
    have b := cp (j n) (c.Ad k⁻¹ v)
    rw [e,adMul c,← adMul c k k⁻¹,mul_inv_cancel,adOne c,quadK h (K.inv_mem hk)] at b
    exact b
  have minus (n : ℕ) : Controls h C (c.exp ((-r n) • X n)) := by
    obtain ⟨k,hk,e⟩ := (hx n).2.2.2.2
    intro v
    have b := cm (j n) v
    rw [e,mul_inv_rev,adMul c,quadK h (K.inv_mem hk)] at b
    rw [neg_smul,expMinus c]
    exact b
  have zeroP (n : ℕ) : (fun _ : ℕ => (0 : E)) n ∈ pSpace c K := pZero h
  have tp : ∀ t : ℝ, 0 ≤ t → Controls h C (line c 0 1 A t) := by
    refine limitLine h D.direct zeroP xp tendsto_const_nhds tx tr 1 C idC ?_
    intro n
    simpa only [line,smul_zero,c.exp_zero,one_mul] using plus n
  have tm : ∀ t : ℝ, 0 ≤ t → Controls h C (line c A 1 0 t) := by
    refine limitLine h D.direct xp zeroP tx tendsto_const_nhds tr 1 C idC ?_
    intro n
    simpa only [line,smul_zero,c.exp_zero,mul_one] using minus n
  have all (t : ℝ) : Controls h C (c.exp (t • A)) := by
    rcases le_total 0 t with ht | ht
    · simpa only [line,smul_zero,c.exp_zero,one_mul] using tp t ht
    · simpa only [line,smul_zero,c.exp_zero,mul_one,neg_neg] using tm (-t) (neg_nonneg.mpr ht)
  have cent := D.centralRay A hA C all
  have terr : Tendsto (fun n => ‖h.q (X n - A)‖) atTop (𝓝 0) := by
    have b := ((h.q.continuous.tendsto (A-A)).comp (tx.sub_const A)).norm
    simpa only [Function.comp_def,sub_self,map_zero,norm_zero] using b
  obtain ⟨n,hn,he⟩ := ((tr.eventually (eventually_gt_atTop (2*D.F g))).and
    (terr.eventually (Iio_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))).exists
  obtain ⟨u,eu⟩ := conj (j n)
  obtain ⟨k,hk,ek⟩ := (hx n).2.2.2.2
  have pos := (hx n).1
  have b := D.stable ((-r n) • A) (pScale hA _) (cent _) u g
  have comm (s : ℝ) : Commute (c.exp (s • ((-r n) • A))) (c.exp (s • (r n • X n))) := by
    rw [smul_smul]
    exact cent _ _
  have es : (-r n) • A + r n • X n = r n • (X n - A) := by
    rw [neg_smul,smul_sub,sub_eq_add_neg,add_comm]
  rw [← eu,ek,← mul_assoc,← expAddComm c _ _ comm,es,D.rightK _ hk,
    D.along _ (pSub h (xp n) hA),map_smul,norm_smul,Real.norm_eq_abs,
    abs_neg,abs_of_pos pos,ha,mul_one] at b
  change 2 * D.F g < r n at hn
  change ‖h.q (X n - A)‖ < 1/2 at he
  linarith [mul_lt_mul_of_pos_left he pos]

/-- Endpoint displacement bounds on successively longer segments give
precisely the compact-closure hypothesis of the ray centralizer theorem. -/
theorem rayCompact {X : ℕ → E} {A : E} {r : ℕ → ℝ}
    (hX : ∀ n, X n ∈ pSpace c K) (tx : Tendsto X atTop (𝓝 A))
    (tr : Tendsto r atTop atTop) (g : G) (R : ℝ)
    (last : ∀ n, D.F (line c (X n) g (X n) (r n)) ≤ R) :
    IsCompact (closure ((fun t : ℝ => c.exp ((-t) • A) * g * c.exp (t • A)) '' Set.Ici 0)) := by
  let b := max (D.F g) R
  obtain ⟨C,hC⟩ := compactControls h D.direct _ (D.compactSublevel b)
  change ∀ u : G, D.F u ≤ max (D.F g) R → Controls h C u at hC
  have idC : Controls h C 1 := hC 1 (by
    change D.F 1 ≤ b
    rw [D.vanish 1 K.one_mem]
    exact (D.nonneg g).trans (le_max_left _ _))
  have cp : ∀ t : ℝ, 0 ≤ t → Controls h C (line c A g A t) := by
    refine limitLine h D.direct hX hX tx tx tr g C (hC g (le_max_left _ _)) ?_
    intro n
    exact hC _ ((last n).trans (le_max_right _ _))
  have cm : ∀ t : ℝ, 0 ≤ t → Controls h C (line c A g⁻¹ A t) := by
    refine limitLine h D.direct hX hX tx tx tr g⁻¹ C (hC g⁻¹ ?_) ?_
    · change D.F g⁻¹ ≤ b
      rw [D.inv]
      exact le_max_left _ _
    · intro n
      apply hC
      change D.F (line c (X n) g⁻¹ (X n) (r n)) ≤ b
      rw [← lineInv c,D.inv]
      exact (last n).trans (le_max_right _ _)
  let w : Set.Ici (0 : ℝ) → G := fun t => line c A g A t.val
  have conj (t : Set.Ici (0 : ℝ)) : ∃ u : G, w t = u⁻¹*g*u := by
    refine ⟨c.exp (t.val • A),?_⟩
    simp only [w,line,neg_smul,expMinus c]
  obtain ⟨S,hS⟩ := D.boundOrbit g w conj C idC (fun t => cp _ t.property)
    (fun t => by unfold w; rw [lineInv c]; exact cm _ t.property)
  have sub : (fun t : ℝ => c.exp ((-t) • A) * g * c.exp (t • A)) '' Set.Ici 0 ⊆
      {u : G | D.F u ≤ S} := by
    rintro _ ⟨t,ht,rfl⟩
    exact hS ⟨t,ht⟩
  exact (D.compactSublevel S).of_isClosed_subset isClosed_closure
    (closure_minimal sub (D.compactSublevel S).isClosed)

end ComplexFiberBundle.Analysis.HarmonicMaps.Cartan.Gauge
end