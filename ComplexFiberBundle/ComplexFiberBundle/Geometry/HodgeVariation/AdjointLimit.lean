import ComplexFiberBundle.Geometry.HodgeVariation.AdjointMoment
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

/-- Convergence tested in arbitrary complex coordinates, without choosing
a norm on the Lie algebra of an adjoint frame. -/
def CoordLimit (f : ℕ → L) (x : L) : Prop :=
  ∀ l : L →ₗ[ℂ] ℂ, Tendsto (fun n => l (f n)) atTop (𝓝 (l x))

variable {f g : ℕ → L} {x y : L} {F : ℕ → Module.End ℂ L} {T : Module.End ℂ L}

omit [FiniteDimensional ℂ L] in
theorem CoordLimit.unique (h : CoordLimit f x) (k : CoordLimit g y)
    (he : f =ᶠ[atTop] g) (P : HiggsData J) : x = y := by
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro v
  rw [P.reduction.symmetric x v, P.reduction.symmetric y v]
  exact tendsto_nhds_unique ((h (P.reduction.pair v)).congr' (he.mono fun _ hn => congrArg (P.reduction.pair v) hn)) (k _)

omit [FiniteDimensional ℂ L] in
theorem CoordLimit.map (h : CoordLimit f x) (U : Module.End ℂ L) :
    CoordLimit (fun n => U (f n)) (U x) := fun l => h (l.comp U)

omit [FiniteDimensional ℂ L] in
theorem CoordLimit.scale {r : ℕ → ℂ} (h : CoordLimit f x) (hr : Tendsto r atTop (𝓝 0)) :
    CoordLimit (fun n => r n • f n) 0 := by
  intro l
  simpa only [map_smul, smul_eq_mul, map_zero, zero_mul] using hr.mul (h l)

theorem CoordLimit.apply (h : CoordLimit f x) (hF : ∀ u, CoordLimit (fun n => F n u) (T u)) :
    CoordLimit (fun n => F n (f n)) (T x) := by
  intro l
  let b := Module.finBasis ℂ L
  have he (R : Module.End ℂ L) (u : L) : l (R u) =
      ∑ k, b.coord k u * l (R (b k)) := by
    calc
      _ = l (R (∑ k, b.coord k u • b k)) := by simp only [Module.Basis.coord_apply,b.sum_repr]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [show (fun n => l (F n (f n))) = _ from funext (fun n => he (F n) (f n)), he T x]
  exact tendsto_finsetSum _ fun k _ => (h (b.coord k)).mul (hF (b k) l)

theorem CoordLimit.lie (h : CoordLimit f x) (k : CoordLimit g y) :
    CoordLimit (fun n => ⁅f n,g n⁆) ⁅x,y⁆ := by
  refine k.apply (F := fun n => ad ℂ L (f n)) (T := ad ℂ L x) ?_
  intro u
  have hh := h.map (-ad ℂ L u)
  simpa only [LinearMap.neg_apply, ad_apply, lie_skew] using hh

theorem CoordLimit.pair (h : CoordLimit f x) (k : CoordLimit g y) (P : HiggsData J) :
    Tendsto (fun n => P.reduction.pair (f n) (g n)) atTop (𝓝 (P.reduction.pair x y)) := by
  let b := Module.finBasis ℂ L
  have he (v w : L) : P.reduction.pair v w =
      ∑ i, b.coord i v * P.reduction.pair (b i) w := by
    calc
      _ = P.reduction.pair (∑ i, b.coord i v • b i) w := by
        simp only [Module.Basis.coord_apply,b.sum_repr]
      _ = _ := by simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul]
  rw [show (fun n => P.reduction.pair (f n) (g n)) = _ from
    funext (fun n => he (f n) (g n)), he x y]
  exact tendsto_finsetSum _ fun i _ => (h (b.coord i)).mul (k (P.reduction.pair (b i)))

/-- Pointwise bracket and Killing form are closed under coordinate limits. -/
theorem lie_limit (C : HitchinConnection P D)
    (hF : ∀ u, CoordLimit (fun n => F n u) (T u))
    (he : ∀ᶠ n in atTop, Function.Bijective (F n) ∧ ∀ u v, F n ⁅u,v⁆ = ⁅F n u,F n v⁆) :
    Function.Bijective T ∧ (∀ u v, T ⁅u,v⁆ = ⁅T u,T v⁆) ∧
    ∀ u v, P.reduction.pair (T u) (T v) = P.reduction.pair u v := by
  have hp (u v) : P.reduction.pair (T u) (T v) = P.reduction.pair u v := by
    refine tendsto_nhds_unique ((hF u).pair (hF v) P) (tendsto_const_nhds.congr' ?_)
    filter_upwards [he] with n hn
    exact (automorphism_pair C (LinearEquiv.ofBijective (F n) hn.1) hn.2 u v).symm
  have hi : Function.Injective T := by
    intro u v huv
    apply P.reduction.pair.injective
    apply LinearMap.ext
    intro w
    rw [← hp u w, ← hp v w, huv]
  refine ⟨⟨hi,LinearMap.surjective_of_injective hi⟩, ?_, hp⟩
  intro u v
  exact (hF ⁅u,v⁆).unique ((hF u).lie (hF v)) (he.mono fun _ hn => hn.2 _ _) P

def dual (P : HiggsData J) (T : Module.End ℂ L) (v : L) : L :=
  P.reduction.pair.symm ((P.reduction.pair v).comp T)

omit [FiniteDimensional ℂ L] in
theorem dual_coord (P : HiggsData J) (T : Module.End ℂ L) (v x : L) :
    P.reduction.pair x (dual P T v) = P.reduction.pair v (T x) := by
  rw [P.reduction.symmetric,dual,LinearEquiv.apply_symm_apply]
  rfl

omit [FiniteDimensional ℂ L] in
theorem dual_limit (P : HiggsData J)
    (hF : ∀ u, CoordLimit (fun n => F n u) (T u)) (v : L) :
    CoordLimit (fun n => dual P (F n) v) (dual P T v) := by
  intro l
  obtain ⟨x,rfl⟩ := P.reduction.pair.surjective l
  simp_rw [dual_coord]
  exact hF x (P.reduction.pair v)

theorem dual_scaled (C : HitchinConnection P D) (R : Module.End ℂ L)
    (hi : Function.Bijective R) (hR : ∀ u v, R ⁅u,v⁆ = ⁅R u,R v⁆)
    (c : ℂ) (u : L) : dual P (c • R) (R u) = c • u := by
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro v
  rw [P.reduction.symmetric _ v,dual_coord, LinearMap.smul_apply, map_smul,
    show P.reduction.pair (R u) (R v) = P.reduction.pair u v from
      automorphism_pair C (LinearEquiv.ofBijective R hi) hR u v, map_smul, LinearMap.smul_apply]

theorem square_bracket (C : HitchinConnection P D) (R : Module.End ℂ L)
    (hi : Function.Bijective R) (hR : ∀ u v, R ⁅u,v⁆ = ⁅R u,R v⁆)
    (c : ℂ) (u v : L) :
    ⁅(c • R) u, ⁅(c • R) u,v⁆⁆ = (c • R) ⁅u,⁅u,dual P (c • R) v⁆⁆ := by
  obtain ⟨w,rfl⟩ := hi.2 v
  rw [dual_scaled C R hi hR]
  simp only [LinearMap.smul_apply, smul_lie, lie_smul, map_smul, hR]

/-- A rescaling by a vanishing scalar has abelian image. The square of
the adjoint of each image vector maps into that image, so its cube is zero. -/
theorem null_limit (C : HitchinConnection P D) {r : ℕ → ℂ}
    (hr : Tendsto r atTop (𝓝 0))
    (hF : ∀ u, CoordLimit (fun n => (r n • F n) u) (T u))
    (he : ∀ᶠ n in atTop, Function.Bijective (F n) ∧ ∀ u v, F n ⁅u,v⁆ = ⁅F n u,F n v⁆) :
    (∀ u v, ⁅T u,T v⁆ = 0) ∧ (∀ u v : L, ⁅T u,⁅T u,⁅T u,v⁆⁆⁆ = 0) := by
  have hc (u v) : ⁅T u,T v⁆ = 0 := by
    refine ((hF u).lie (hF v)).unique ((hF ⁅u,v⁆).scale hr) ?_ P
    filter_upwards [he] with n hn
    simp only [LinearMap.smul_apply, smul_lie, lie_smul, hn.2]
  refine ⟨hc, ?_⟩
  intro u v
  have hk : CoordLimit (fun _ => v) v := fun _ => tendsto_const_nhds
  have h := ((dual_limit P hF v).map (ad ℂ L u)).map (ad ℂ L u)
  have h' := h.apply hF
  have heq : ⁅T u,⁅T u,v⁆⁆ = T ⁅u,⁅u,dual P T v⁆⁆ :=
    ((hF u).lie ((hF u).lie hk)).unique h'
      (he.mono fun n hn => square_bracket C (F n) hn.1 hn.2 (r n) u v) P
  rw [heq, hc]

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
