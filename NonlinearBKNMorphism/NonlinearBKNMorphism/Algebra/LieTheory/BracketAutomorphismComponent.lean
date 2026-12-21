import NonlinearBKNMorphism.Algebra.LieTheory.BracketStabilizerChart
import NonlinearBKNMorphism.Geometry.FlatBundles.UniversalCoverFromPaths
import Mathlib.Topology.UnitInterval

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
The identity path component of the bracket stabilizer inherits the
operator coordinates. The chart records both matrix and inverse matrix.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff unitInterval
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Local holomorphic matrix coordinates, also usable on a covering group. -/
structure OperatorChart (B : E →L[ℂ] COp E) (P : COp E →L[ℂ] E)
    (H : Type u) [TopologicalSpace H] [Group H] where
  rep : H →* COp E
  chart : OpenPartialHomeomorph H E
  mem : (1 : H) ∈ chart.source
  read : ∀ x ∈ chart.source, chart x = P (rep x - 1)
  u : E → COp E
  v : E → COp E
  deriv : HasFDerivAt u B 0
  write : ∀ z ∈ chart.target, ContDiffAt ℂ ⊤ u z ∧ ContDiffAt ℂ ⊤ v z ∧
    rep (chart.symm z) = u z ∧ rep ((chart.symm z)⁻¹) = v z

private abbrev Autom (B : E →L[ℂ] COp E) := {z : EndPair E // PreservingPair B z}

private theorem inversePair {B : E →L[ℂ] COp E} {a : EndPair E}
    (ha : PreservingPair B a) : PreservingPair B (a.2,a.1) := by
  have l (x : E) : a.2 (a.1 x) = x := DFunLike.congr_fun ha.1 x
  have r (x : E) : a.1 (a.2 x) = x := DFunLike.congr_fun ha.2.1 x
  refine ⟨ha.2.1,ha.1,?_⟩
  intro x y
  change a.2 (B x y) = B (a.2 x) (a.2 y)
  have h := ha.2.2 (a.2 x) (a.2 y)
  rw [r,r] at h
  rw [← h,l]

private theorem productPair {B : E →L[ℂ] COp E} {a b : EndPair E}
    (ha : PreservingPair B a) (hb : PreservingPair B b) :
    PreservingPair B (a.1 * b.1,b.2 * a.2) := by
  refine ⟨?_,?_,?_⟩
  · change b.2 * a.2 * (a.1 * b.1) = 1
    rw [mul_assoc,← mul_assoc a.2,ha.1,one_mul,hb.1]
  · change a.1 * b.1 * (b.2 * a.2) = 1
    rw [mul_assoc,← mul_assoc b.1,hb.2.1,one_mul,ha.2.1]
  · intro x y
    change a.1 (b.1 (B x y)) = B (a.1 (b.1 x)) (a.1 (b.1 y))
    rw [hb.2.2,ha.2.2]

private instance automGroup (B : E →L[ℂ] COp E) : Group (Autom B) where
  one := ⟨(1,1),one_mul _,one_mul _,fun _ _ => rfl⟩
  mul a b := ⟨(a.val.1 * b.val.1,b.val.2 * a.val.2),productPair a.property b.property⟩
  inv a := ⟨(a.val.2,a.val.1),inversePair a.property⟩
  mul_assoc a b c := Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _).symm)
  one_mul a := Subtype.ext (Prod.ext (one_mul _) (mul_one _))
  mul_one a := Subtype.ext (Prod.ext (mul_one _) (one_mul _))
  inv_mul_cancel a := Subtype.ext (Prod.ext a.property.1 a.property.1)

private instance automTopology (B : E →L[ℂ] COp E) : IsTopologicalGroup (Autom B) where
  continuous_mul := by
    have a : Continuous (fun p : Autom B × Autom B => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have b : Continuous (fun p : Autom B × Autom B => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact ((a.fst.mul b.fst).prodMk (b.snd.mul a.snd)).subtype_mk _
  continuous_inv := by
    have a : Continuous (fun p : Autom B => p.val) := continuous_subtype_val
    exact (a.snd.prodMk a.fst).subtype_mk _

private def pathGroup (M : Type u) [Group M] [TopologicalSpace M] [IsTopologicalGroup M] :
    Subgroup M where
  carrier := {x | Joined 1 x}
  one_mem' := ⟨Path.refl 1⟩
  mul_mem' := by
    rintro x y ⟨p⟩ ⟨q⟩
    exact ⟨{ toFun := fun t => p t * q t
             continuous_toFun := p.continuous.mul q.continuous
             source' := by simp only [p.source,q.source,one_mul]
             target' := by simp only [p.target,q.target] }⟩
  inv_mem' := by
    rintro x ⟨p⟩
    exact ⟨{ toFun := fun t => (p t)⁻¹
             continuous_toFun := p.continuous.inv
             source' := by simp only [p.source,inv_one]
             target' := by simp only [p.target] }⟩

private theorem pathGroupConnected (M : Type u) [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] : PathConnectedSpace (pathGroup M) := by
  have join (x : pathGroup M) : Joined (1 : pathGroup M) x := by
    obtain ⟨p⟩ := (show Joined (1 : M) x.val from x.property)
    have ht (t : I) : p t ∈ pathGroup M :=
      ⟨(p.subpath 0 t).cast p.source.symm rfl⟩
    exact ⟨{ toFun := fun t => ⟨p t,ht t⟩
             continuous_toFun := p.continuous.subtype_mk ht
             source' := Subtype.ext p.source
             target' := Subtype.ext p.target }⟩
  exact ⟨⟨1⟩,fun x y => (join x).symm.trans (join y)⟩

/-- The connected matrix group supplied by the bracket stabilizer. -/
theorem automorphismComponent [FiniteDimensional ℂ E]
    (B : E →L[ℂ] COp E) (hi : Function.Injective B)
    (leib : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (inner : ∀ D : COp E, (∀ x y, D (B x y) = B (D x) y + B x (D y)) →
      ∃ x, B x = D) :
    ∃ P : COp E →L[ℂ] E, (∀ x, P (B x) = x) ∧
      ∃ (H : Type u) (_ : TopologicalSpace H) (_ : Group H),
        IsTopologicalGroup H ∧ PathConnectedSpace H ∧ Nonempty (OperatorChart B P H) := by
  classical
  obtain ⟨P,a,hp,a0,da,ha,back⟩ := stabilizerCoordinates B hi leib inner
  let M := Autom B
  let H := pathGroup M
  let inc : H → EndPair E := fun g => g.val.val
  have ci : Continuous inc := continuous_subtype_val.comp continuous_subtype_val
  have ii : Function.Injective inc := fun _ _ h => Subtype.ext (Subtype.ext h)
  let f : H → E := fun g => P ((inc g).1 - 1)
  have cf : Continuous f := P.continuous.comp (ci.fst.sub continuous_const)
  have f1 : f 1 = 0 := by change P (1-1) = 0; rw [sub_self,map_zero]
  have lift : ∀ᶠ x in 𝓝 (0 : E), ∃ g : H, inc g = a x := by
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ha
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
    have mem (t : I) : t.val • x ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
      have h := mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg x)
      rw [one_mul] at h
      exact lt_of_le_of_lt h (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
    let p : I → M := fun t => ⟨a (t.val • x),(hs (mem t)).2.1⟩
    have cp : Continuous p := by
      have c : Continuous (fun t : I => a (t.val • x)) := by
        apply continuous_iff_continuousAt.mpr
        intro t
        exact (hs (mem t)).1.continuousAt.comp
          (f := fun s : I => s.val • x) (continuous_subtype_val.smul continuous_const).continuousAt
      exact c.subtype_mk _
    have p0 : p 0 = 1 := by
      apply Subtype.ext
      change a ((0 : ℝ) • x) = (1,1)
      rw [zero_smul,a0]
    have hm : p 1 ∈ H :=
      ⟨{ toFun := p, continuous_toFun := cp, source' := p0, target' := rfl }⟩
    refine ⟨⟨p 1,hm⟩,?_⟩
    change a ((1 : ℝ) • x) = a x
    rw [one_smul]
  let b : E → H := fun x => if h : ∃ g : H, inc g = a x then h.choose else 1
  have bi : ∀ᶠ x in 𝓝 (0 : E), inc (b x) = a x := by
    filter_upwards [lift] with x hx
    dsimp only [b]
    rw [dif_pos hx]
    exact hx.choose_spec
  let ok (x : E) := ContinuousAt b x ∧ f (b x) = x ∧ inc (b x) = a x ∧ ContDiffAt ℂ ⊤ a x
  have good : ∀ᶠ x in 𝓝 (0 : E), ok x := by
    have iw : interior {x | inc (b x) = a x} ∈ 𝓝 (0 : E) :=
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr bi)
    filter_upwards [iw,ha] with x hx h
    have e : (fun y => inc (b y)) =ᶠ[𝓝 x] a := mem_interior_iff_mem_nhds.mp hx
    have e' : inc (b x) = a x := e.eq_of_nhds
    have cb : ContinuousAt (fun y => inc (b y)) x := h.1.continuousAt.congr e.symm
    refine ⟨?_,?_,e',h.1⟩
    · apply tendsto_subtype_rng.mpr
      apply tendsto_subtype_rng.mpr
      exact cb
    · change P ((inc (b x)).1 - 1) = x
      rw [e']
      exact h.2.2
  have left : ∀ᶠ g in 𝓝 (1 : H), b (f g) = g := by
    have ti : Tendsto inc (𝓝 (1 : H)) (𝓝 ((1 : COp E),(1 : COp E))) := ci.tendsto 1
    have tf : Tendsto f (𝓝 (1 : H)) (𝓝 0) := by simpa only [f1] using cf.tendsto 1
    filter_upwards [ti.eventually back,tf.eventually bi] with g hg he
    apply ii
    rw [he]
    exact hg g.val.property
  let S := interior {g : H | b (f g) = g}
  let T := interior {x : E | ok x}
  have hs (g : H) (h : g ∈ S) : b (f g) = g := interior_subset h
  have ht (x : E) (h : x ∈ T) : ok x := interior_subset h
  have s1 : (1 : H) ∈ S := mem_interior_iff_mem_nhds.mpr left
  have t0 : (0 : E) ∈ T := mem_interior_iff_mem_nhds.mpr good
  have os : IsOpen S := isOpen_interior
  have ot : IsOpen T := isOpen_interior
  let c : OpenPartialHomeomorph H E := {
    toFun := f
    invFun := b
    source := S ∩ f ⁻¹' T
    target := T ∩ b ⁻¹' S
    map_source' := by
      intro g hg
      refine ⟨hg.2,?_⟩
      change b (f g) ∈ S
      rw [hs g hg.1]
      exact hg.1
    map_target' := by
      intro x hx
      refine ⟨hx.2,?_⟩
      change f (b x) ∈ T
      rw [(ht x hx.1).2.1]
      exact hx.1
    left_inv' := fun g hg => hs g hg.1
    right_inv' := fun x hx => (ht x hx.1).2.1
    open_source := os.inter (ot.preimage cf)
    open_target := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      exact inter_mem (ot.mem_nhds hx.1) ((ht x hx.1).1 (os.mem_nhds hx.2))
    continuousOn_toFun := cf.continuousOn
    continuousOn_invFun := fun x hx => (ht x hx.1).1.continuousWithinAt }
  let ρ : H →* COp E := {
    toFun := fun g => (inc g).1
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  refine ⟨P,hp,H,inferInstance,inferInstance,inferInstance,pathGroupConnected M,⟨?_⟩⟩
  refine {
    rep := ρ
    chart := c
    mem := ⟨s1,?_⟩
    read := fun _ _ => rfl
    u := fun x => (a x).1
    v := fun x => (a x).2
    deriv := da
    write := ?_ }
  · change f 1 ∈ T
    rw [f1]
    exact t0
  · intro x hx
    have g := ht x hx.1
    exact ⟨g.2.2.2.fst,g.2.2.2.snd,congrArg Prod.fst g.2.2.1,
      congrArg Prod.snd g.2.2.1⟩

end ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration
end
