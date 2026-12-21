import NonlinearBKNMorphism.Analysis.HarmonicMaps.RadialCartanDistance

/-! Interpolation on Cartan segments for the bounded-displacement argument
of Theorem 5.16. We use the adjoint action and the invariant tangent
metric. The two endpoint bounds propagate by a midpoint inequality. -/

noncomputable section
open Filter Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Cartan

variable {G : Type*} {E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : ExpChart G E} {K : Subgroup G} (h : TangentMetric c K V)

def pairing (x y : E) : ℝ := inner ℝ (h.q x) (h.q y) +
  inner ℝ (h.q (Complex.I • x)) (h.q (Complex.I • y))

def quad (x : E) : ℝ := pairing h x x

def Controls (C : ℝ) (g : G) : Prop := ∀ x : E, quad h (c.Ad g x) ≤ C * quad h x

def line (c : ExpChart G E) (X : E) (g : G) (Y : E) (t : ℝ) : G :=
  c.exp ((-t) • X) * g * c.exp (t • Y)

theorem lineZero (c : ExpChart G E) (X : E) (g : G) (Y : E) : line c X g Y 0 = g := by
  simp only [line,neg_zero,zero_smul,c.exp_zero,one_mul,mul_one]

theorem lineInv (c : ExpChart G E) (X : E) (g : G) (t : ℝ) :
    (line c X g X t)⁻¹ = line c X g⁻¹ X t := by
  simp only [line,neg_smul,expMinus c,mul_inv_rev,inv_inv,mul_assoc]

theorem lineShift (c : ExpChart G E) (X : E) (g : G) (Y : E) (s t : ℝ) :
    line c X g Y s * c.exp (t • Y) = c.exp (t • X) * line c X g Y (s+t) := by
  simp only [line,mul_assoc,← c.exp_add]
  rw [← mul_assoc (c.exp (t • X)), ← c.exp_add, show t + -(s+t) = -s by ring]

theorem pairingSym (x y : E) : pairing h x y = pairing h y x := by
  unfold pairing
  exact congrArg₂ (fun a b : ℝ => a+b) (real_inner_comm _ _) (real_inner_comm _ _)

theorem quadNonneg (x : E) : 0 ≤ quad h x := by
  simp only [quad,pairing,real_inner_self_eq_norm_sq]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem quadPos (direct : Direct c K) {x : E} (hx : x ≠ 0) : 0 < quad h x := by
  by_contra! hn
  simp only [quad,pairing,real_inner_self_eq_norm_sq] at hn
  have a : h.q x = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖h.q (Complex.I • x)‖]
  have b : h.q (Complex.I • x) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖h.q x‖]
  exact hx (direct x ((h.kernel _).mp a) ((h.kernel _).mp b))

theorem quadScale (t : ℝ) (x : E) : quad h (t • x) = t^2 * quad h x := by
  have e : Complex.I • (t • x) = t • (Complex.I • x) := (imaginary E).map_smul t x
  simp only [quad,pairing,e,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem quadK {k : G} (hk : k ∈ K) (x : E) : quad h (c.Ad k x) = quad h x := by
  simp only [quad,pairing,← map_smul (c.Ad k),real_inner_self_eq_norm_sq,h.invariant k hk]

theorem quadContinuous : Continuous (quad h) := by
  have a : Continuous (fun x : E => h.q (Complex.I • x)) :=
    h.q.continuous.comp (imaginary E).continuous
  change Continuous (fun x : E => pairing h x x)
  simp only [pairing,real_inner_self_eq_norm_sq]
  exact (h.q.continuous.norm.pow 2).add (a.norm.pow 2)

theorem pairingBound (x y : E) : 2 * pairing h x y ≤ quad h x + quad h y := by
  have hn := quadNonneg h (x-y)
  simp only [quad,pairing,smul_sub,map_sub,inner_sub_left,inner_sub_right] at hn ⊢
  have a : inner ℝ (h.q y) (h.q x) = inner ℝ (h.q x) (h.q y) := real_inner_comm _ _
  have b : inner ℝ (h.q (Complex.I • y)) (h.q (Complex.I • x)) =
      inner ℝ (h.q (Complex.I • x)) (h.q (Complex.I • y)) := real_inner_comm _ _
  linarith

theorem pairingD {f g : ℝ → E} {x y : E} {t : ℝ}
    (df : HasDerivAt f x t) (dg : HasDerivAt g y t) :
    HasDerivAt (fun s => pairing h (f s) (g s))
      (pairing h x (g t) + pairing h (f t) y) t := by
  have f₁ : HasDerivAt (fun s => h.q (f s)) (h.q x) t :=
    h.q.hasFDerivAt.comp_hasDerivAt t df
  have g₁ : HasDerivAt (fun s => h.q (g s)) (h.q y) t :=
    h.q.hasFDerivAt.comp_hasDerivAt t dg
  have f₂ : HasDerivAt (fun s => h.q (Complex.I • f s)) (h.q (Complex.I • x)) t :=
    (h.q.comp (imaginary E)).hasFDerivAt.comp_hasDerivAt t df
  have g₂ : HasDerivAt (fun s => h.q (Complex.I • g s)) (h.q (Complex.I • y)) t :=
    (h.q.comp (imaginary E)).hasFDerivAt.comp_hasDerivAt t dg
  unfold pairing
  convert (HasDerivAt.inner ℝ f₁ g₁).add (HasDerivAt.inner ℝ f₂ g₂) using 1
  ring

theorem quadD {f : ℝ → E} {x : E} {t : ℝ} (df : HasDerivAt f x t) :
    HasDerivAt (fun s => quad h (f s)) (2 * pairing h (f t) x) t := by
  have d := pairingD h df df
  rw [pairingSym h x (f t), ← two_mul] at d
  exact d

/-- Differentiating compact invariance makes ad of an imaginary compact
vector symmetric for the real pairing on the whole complex Lie algebra. -/
theorem adSymmetric (A : E) (hA : A ∈ pSpace c K) (x y : E) :
    pairing h (c.ad A x) y = pairing h x (c.ad A y) := by
  obtain ⟨X,hX,rfl⟩ := hA
  have skew (u v : E) : inner ℝ (h.q (c.ad X u)) (h.q v) +
      inner ℝ (h.q u) (h.q (c.ad X v)) = 0 := by
    let f := fun (w : E) (t : ℝ) => h.q (c.Ad (c.exp (t • X)) w)
    have df (w : E) : HasDerivAt (f w) (h.q (c.ad X w)) 0 :=
      h.q.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (adVelocity c X w)
    have dh := HasDerivAt.inner ℝ (df u) (df v)
    have eq : (fun t => inner ℝ (f u t) (f v t)) =
        fun _ : ℝ => inner ℝ (h.q u) (h.q v) :=
      funext fun t => invariant_pairing c K h _ (hX t) u v
    rw [eq] at dh
    have e := dh.unique (hasDerivAt_const (0 : ℝ) _)
    simpa only [f,zero_smul,c.exp_zero,adOne c,add_comm] using e
  have ai (v : E) : c.ad (Complex.I • X) v = Complex.I • c.ad X v :=
    congrArg (fun L : E →L[ℂ] E => L v)
      (map_smul (fderiv ℂ (fun z : E => c.Ad (c.exp z)) 0) Complex.I X)
  have a := skew (Complex.I • x) y
  have b := skew x (Complex.I • y)
  rw [map_smul (c.ad X)] at a b
  simp only [pairing,ai,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,
    inner_neg_left,inner_neg_right]
  linarith

theorem expSymmetric (A : E) (hA : A ∈ pSpace c K) (t : ℝ) (x y : E) :
    pairing h (c.Ad (c.exp (t • A)) x) y = pairing h x (c.Ad (c.exp (t • A)) y) := by
  let f := fun s : ℝ => c.Ad (c.exp (s • A)) x
  let g := fun s : ℝ => c.Ad (c.exp ((t-s) • A)) y
  let u := fun s => pairing h (f s) (g s)
  have dz (s : ℝ) : HasDerivAt u 0 s := by
    have df : HasDerivAt f (c.ad A (f s)) s := adRayDerivative c A x s
    have dg : HasDerivAt g (-(c.ad A (g s))) s := by
      have ds : HasDerivAt (fun r : ℝ => t-r) (-1) s := (hasDerivAt_id' s).const_sub t
      simpa only [g,Function.comp_def,neg_smul,one_smul] using
        (adRayDerivative c A y (t-s)).scomp s ds
    have d := pairingD h df dg
    have neg (a b : E) : pairing h a (-b) = -pairing h a b := by
      simp only [pairing,smul_neg,map_neg,inner_neg_right]; ring
    rw [adSymmetric h A hA, neg, add_neg_cancel] at d
    exact d
  have e : u t = u 0 := is_const_of_deriv_eq_zero
    (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0
  simpa only [u,f,g,sub_self,sub_zero,zero_smul,c.exp_zero,adOne c] using e

private def ratio {T : Type*} (a : T → G) (p : T × E) : ℝ :=
  quad h (c.Ad (a p.1) p.2) / quad h p.2

private theorem sphereNe {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) : x ≠ 0 := by
  intro e
  rw [e,Metric.mem_sphere,dist_self] at hx
  exact zero_ne_one hx

private theorem ratioContinuous {T : Type*} [TopologicalSpace T] (a : T → G)
    (ha : Continuous a) (direct : Direct c K) (S : Set T) :
    ContinuousOn (ratio h a) (S ×ˢ Metric.sphere (0 : E) 1) := by
  have hc : Continuous (fun p : T × E => c.Ad (a p.1) p.2) :=
    ((adContinuous c).comp (ha.comp continuous_fst)).clm_apply continuous_snd
  exact ((quadContinuous h).comp hc).continuousOn.div
    ((quadContinuous h).comp continuous_snd).continuousOn
    (fun _ hp => (quadPos h direct (sphereNe hp.2)).ne')

private theorem controlSphere (direct : Direct c K) (g : G) (C : ℝ)
    (hs : ∀ v ∈ Metric.sphere (0 : E) 1, quad h (c.Ad g v) / quad h v ≤ C) :
    Controls h C g := by
  intro v
  by_cases hz : v = 0
  · simp only [hz,map_zero,quad,pairing,smul_zero,inner_zero_left,zero_add,mul_zero,le_refl]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hz
  let t := ‖v‖⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have hu : t • v ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ hp.ne'
  have b := (div_le_iff₀ (quadPos h direct (sphereNe hu))).mp (hs _ hu)
  rw [adScale c,quadScale,quadScale,mul_left_comm C] at b
  by_contra! hn
  exact (not_lt_of_ge b) (mul_lt_mul_of_pos_left hn (sq_pos_of_pos ht))

theorem compactControls (direct : Direct c K) (S : Set G) (hs : IsCompact S) :
    ∃ C : ℝ, ∀ g ∈ S, Controls h C g := by
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  have b := ((hs.prod (isCompact_sphere (0 : E) 1)).image_of_continuousOn
    (ratioContinuous h id continuous_id direct S)).bddAbove
  obtain ⟨C,hC⟩ := b
  refine ⟨C,fun g hg => controlSphere h direct g C ?_⟩
  intro v hv
  exact hC ⟨(g,v),⟨hg,hv⟩,rfl⟩

private theorem stationary {g : G} {v : E} {M : ℝ}
    (upper : Controls h M g) (eq : quad h (c.Ad g v) = M * quad h v) (y : E) :
    pairing h (c.Ad g v) (c.Ad g y) = M * pairing h v y := by
  let f := fun s : ℝ => v + s • y
  have d : HasDerivAt f y 0 := (rayD y).const_add v
  have d' : HasDerivAt (fun s => c.Ad g (f s)) (c.Ad g y) 0 :=
    ((c.Ad g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d
  have hm : IsLocalMax (fun s => quad h (c.Ad g (f s)) - M * quad h (f s)) 0 := by
    filter_upwards with s
    have e : f 0 = v := by simp only [f,zero_smul,add_zero]
    simp only [e,eq,sub_self]
    exact sub_nonpos.mpr (upper (f s))
  have hz := hm.hasDerivAt_eq_zero ((quadD h d').sub ((quadD h d).const_mul M))
  simp only [f,zero_smul,add_zero] at hz
  linarith

/-- A maximizing vector on the unit sphere realizes a common bound for
all the adjoint operators on a compact segment. -/
private theorem peakControl (direct : Direct c K) (a : ℝ → G)
    (ca : Continuous a) (r : ℝ)
    (ne : (Set.Icc (0 : ℝ) r ×ˢ Metric.sphere (0 : E) 1).Nonempty) :
    ∃ (m : ℝ) (v : E) (M : ℝ), m ∈ Set.Icc (0 : ℝ) r ∧
      v ∈ Metric.sphere (0 : E) 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) r, Controls h M (a s)) ∧
      quad h (c.Ad (a m) v) = M * quad h v := by
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  let S := Set.Icc (0 : ℝ) r ×ˢ Metric.sphere (0 : E) 1
  have cs : IsCompact S := isCompact_Icc.prod (isCompact_sphere _ _)
  obtain ⟨⟨m,v⟩,⟨hm,hv⟩,top⟩ := cs.exists_isMaxOn ne
    (ratioContinuous h a ca direct (Set.Icc 0 r))
  have best (p : ℝ × E) (hp : p ∈ S) :
      ratio h a p ≤ ratio h a (m,v) := top hp
  refine ⟨m,v,quad h (c.Ad (a m) v) / quad h v,hm,hv,?_,?_⟩
  · intro s hs
    apply controlSphere h direct
    intro y hy
    have b := best (s,y) ⟨hs,hy⟩
    simpa only [ratio] using b
  · exact (div_mul_cancel₀ (quad h (c.Ad (a m) v))
      (quadPos h direct (sphereNe hv)).ne').symm

/-- The squared operator norm on a Cartan segment is bounded by its
endpoint maximum. At a maximizing vector the two equidistant translates
pair to exactly the maximal Rayleigh quotient times the translated norm. -/
theorem interpolate (direct : Direct c K) (X Y : E)
    (hX : X ∈ pSpace c K) (hY : Y ∈ pSpace c K) (g : G) (r C : ℝ)
    (first : Controls h C g) (last : Controls h C (line c X g Y r))
    (t : ℝ) (ht : 0 ≤ t) (htr : t ≤ r) : Controls h C (line c X g Y t) := by
  let a := line c X g Y
  have ca : Continuous a := by
    have u : Continuous (fun s : ℝ => c.exp ((-s) • X)) :=
      (expContinuous c).comp (continuous_neg.smul continuous_const)
    have v : Continuous (fun s : ℝ => c.exp (s • Y)) :=
      (expContinuous c).comp (continuous_id.smul continuous_const)
    exact (u.mul continuous_const).mul v
  apply controlSphere h direct
  intro x hx
  obtain ⟨m,v,M,hm,hv,upper,eq⟩ :=
    peakControl h direct a ca r ⟨(t,x),⟨ht,htr⟩,hx⟩
  have hxM : quad h (c.Ad (a t) x) / quad h x ≤ M :=
    (div_le_iff₀ (quadPos h direct (sphereNe hx))).mpr (upper t ⟨ht,htr⟩ x)
  refine hxM.trans ?_
  by_contra! hbig
  have hm₀ : 0 ≤ m := hm.1
  have hmr : m ≤ r := hm.2
  let d := min m (r-m)
  have hd : 0 ≤ d := le_min hm₀ (sub_nonneg.mpr hmr)
  have hd₁ : d ≤ m := min_le_left _ _
  have hd₂ : d ≤ r-m := min_le_right _ _
  have hl : m-d ∈ Set.Icc (0 : ℝ) r :=
    ⟨sub_nonneg.mpr hd₁,by linarith only [hd,hmr]⟩
  have hr : m+d ∈ Set.Icc (0 : ℝ) r :=
    ⟨add_nonneg hm₀ hd,by linarith only [hd₂]⟩
  let w := c.Ad (c.exp (d • Y)) v
  have hw : w ≠ 0 := by
    intro e
    apply sphereNe hv
    exact adInjective c (c.exp (d • Y))
      (e.trans (map_zero (c.Ad (c.exp (d • Y)))).symm)
  have pos := quadPos h direct hw
  have left : c.Ad (a (m-d)) w = c.Ad (c.exp (d • X)) (c.Ad (a m) v) := by
    unfold w a
    rw [← adMul c, lineShift c, sub_add_cancel, adMul c]
  have right : c.Ad (c.exp (d • X)) (c.Ad (a (m+d)) w) =
      c.Ad (a m) (c.Ad (c.exp (d • Y)) w) := by
    unfold a
    rw [← adMul c, ← lineShift c, adMul c]
  have cross : pairing h (c.Ad (a (m-d)) w) (c.Ad (a (m+d)) w) = M * quad h w := by
    rw [left,expSymmetric h X hX,right,stationary h (upper m hm) eq,
      ← expSymmetric h Y hY] <;> rfl
  have mid := pairingBound h (c.Ad (a (m-d)) w) (c.Ad (a (m+d)) w)
  rw [cross] at mid
  have strict := mul_lt_mul_of_pos_right hbig pos
  rcases le_total m (r-m) with e | e
  · have e₀ : m-d = 0 := by rw [show d = m from min_eq_left e,sub_self]
    have b : Controls h C (a (m-d)) := by
      rw [e₀]; unfold a; rw [lineZero]; exact first
    linarith only [mid,strict,b w,upper _ hr w]
  · have e₀ : m+d = r := by rw [show d = r-m from min_eq_right e]; ring
    have b : Controls h C (a (m+d)) := by rw [e₀]; exact last
    linarith only [mid,strict,b w,upper _ hl w]

theorem limitLine (direct : Direct c K) {X Y : ℕ → E} {A B : E}
    {r : ℕ → ℝ} (hX : ∀ n, X n ∈ pSpace c K) (hY : ∀ n, Y n ∈ pSpace c K)
    (tx : Tendsto X atTop (𝓝 A)) (ty : Tendsto Y atTop (𝓝 B))
    (tr : Tendsto r atTop atTop) (g : G) (C : ℝ) (first : Controls h C g)
    (last : ∀ n, Controls h C (line c (X n) g (Y n) (r n))) :
    ∀ t : ℝ, 0 ≤ t → Controls h C (line c A g B t) := by
  intro t ht v
  have l : Tendsto (fun n => c.exp ((-t) • X n)) atTop (𝓝 (c.exp ((-t) • A))) :=
    ((expContinuous c).tendsto _).comp ((tendsto_const_nhds (x := -t)).smul tx)
  have b : Tendsto (fun n => c.exp (t • Y n)) atTop (𝓝 (c.exp (t • B))) :=
    ((expContinuous c).tendsto _).comp ((tendsto_const_nhds (x := t)).smul ty)
  have cv : Tendsto (fun n => line c (X n) g (Y n) t) atTop (𝓝 (line c A g B t)) :=
    (l.mul (tendsto_const_nhds (x := g))).mul b
  have ca : Continuous (fun a : G => quad h (c.Ad a v)) :=
    (quadContinuous h).comp ((adContinuous c).clm_apply continuous_const)
  refine le_of_tendsto ((ca.tendsto _).comp cv) ?_
  filter_upwards [tr.eventually (eventually_ge_atTop t)] with n hn
  exact interpolate h direct _ _ (hX n) (hY n) g (r n) C first (last n) t ht hn v

end ComplexFiberBundle.Analysis.HarmonicMaps.Cartan
end