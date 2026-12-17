import ComplexFiberBundle.Geometry.HodgeVariation.HiggsMovingFrames

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000

namespace MovingFrames
open BundleTypes

variable {r : Q.Pts → Subtype (stablePair A j.e H e F)}
  {f : Frames Q (fun _ => P) κ Z} {o : Q.Pts}
  (M : MovingFrames (j := j) r f o) (pr : Principal A D H)

omit [Group G] [IsTopologicalGroup G] in
theorem jointGroupAt_congr {a b : Loc Q → G} {p : Loc Q}
    (h : jointGroupAt (D := Q) H a p) (he : b =ᶠ[𝓝 p] a) :
    jointGroupAt (D := Q) H b p := by
  refine ⟨h.1.congr he.symm,?_⟩
  intro l hl
  rw [he.self_of_nhds] at hl
  obtain ⟨w,hw,hw'⟩ := h.2 l hl
  refine ⟨w,hw,?_⟩
  filter_upwards [hw',he] with y hy hy'
  simpa only [Function.comp_apply,hy'] using hy

omit [IsTopologicalGroup G] in
theorem transition_joint (i k : κ × ℂ) (x : S)
    (hi : x ∈ (M.l.e i).source) (hk : x ∈ (M.l.e k).source) :
    jointGroupAt (D := Q) H (M.transitionAt pr i k) (M.l.e i x,o) := by
  have hi' := M.refines.source i hi
  have hk' := M.refines.source k hk
  have di := M.domain i _ ((M.l.e i).map_source hi)
  have dk := M.domain k _ ((M.l.e k).map_source hk)
  rw [M.refines.eq i] at di ⊢
  rw [M.refines.eq k] at dk
  have hm : meets (D := Q) (X := fun _ => S) (fun _ => j.e) i.1 k.1
      (j.e i.1 x,o) := by
    change (j.e i.1).symm (j.e i.1 x) ∈ (j.e k.1).source
    rw [(j.e i.1).left_inv hi']
    exact hk'
  have hd : transition (D := Q) (X := fun _ => S) (fun _ => j.e) i.1 k.1
      (j.e i.1 x,o) ∈ f.domain k.1 (k.2,o) := by
    change (j.e k.1 ((j.e i.1).symm (j.e i.1 x)),o) ∈ _
    rw [(j.e i.1).left_inv hi']
    exact dk
  obtain ⟨v,hv,he⟩ := M.family.2.2 i.1 (i.2,o) k.1 (k.2,o) (j.e i.1 x,o) di hm hd
  apply jointGroupAt_congr hv
  filter_upwards [he,(M.family.1 i.1 (i.2,o)).1.mem_nhds di] with y hy hy'
  have hyf := (M.family.2.1 i.1 (i.2,o) y hy').1
  rw [transitionAt,g,liftAt,liftAt,M.refines.inv i,M.refines.eq i,M.refines.eq k,
    (j.e i.1).right_inv hyf.1]
  exact frame_ratio pr hyf.2.1 hy

def coeff (_M : MovingFrames (j := j) r f o) (i : κ × ℂ) (y : Loc Q) := f.coeff i.1 (i.2,o) y

omit [IsTopologicalGroup G] in
theorem domain_at (i : κ × ℂ) (x : S) (hi : x ∈ (M.l.e i).source) :
    (j.e i.1 x,o) ∈ f.domain i.1 (i.2,o) := by
  have hd := M.domain i _ ((M.l.e i).map_source hi)
  rw [M.refines.eq i] at hd
  exact hd

omit [IsTopologicalGroup G] in
theorem g_action (i k : κ × ℂ) (x : S)
    (hi : x ∈ (M.l.e i).source) (hk : x ∈ (M.l.e k).source)
    (p : Q.Pts) (di : (j.e i.1 x,p) ∈ f.domain i.1 (i.2,o))
    (dk : (j.e k.1 x,p) ∈ f.domain k.1 (k.2,o)) :
    A.R (M.g pr i k x p) (M.liftAt i x p) = M.liftAt k x p := by
  have hiπ : A.π (M.liftAt i x p) = x := by
    rw [liftAt,M.refines.eq i]
    exact (M.family.2.1 _ _ _ di).1.2.1.trans ((j.e i.1).left_inv (M.refines.source i hi))
  have hkπ : A.π (M.liftAt k x p) = x := by
    rw [liftAt,M.refines.eq k]
    exact (M.family.2.1 _ _ _ dk).1.2.1.trans ((j.e k.1).left_inv (M.refines.source k hk))
  obtain ⟨v,hv⟩ := (A.fibers _ _).mp (hiπ.trans hkπ.symm)
  rw [g,frame_ratio pr hiπ hv.symm,hv]

theorem coeff_glue (hc : ComplexSemisimple H e)
    (i k : κ × ℂ) (x : S) (hi : x ∈ (M.l.e i).source) (hk : x ∈ (M.l.e k).source) :
    ∀ᶠ p in 𝓝 o, M.coeff i (M.l.e i x,p) = (M.l.jac i k x) •
      adjointAt H e (M.transitionAt pr i k (M.l.e i x,p)) (M.coeff k (M.l.e k x,p)) := by
  have ei : ContinuousAt (fun p : Q.Pts => (j.e i.1 x,p)) o := continuousAt_const.prodMk continuousAt_id
  have ek : ContinuousAt (fun p : Q.Pts => (j.e k.1 x,p)) o := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ei.eventually ((M.family.1 i.1 (i.2,o)).1.mem_nhds (M.domain_at i x hi)),
    ek.eventually ((M.family.1 k.1 (k.2,o)).1.mem_nhds (M.domain_at k x hk))] with p di dk
  have hi' := M.refines.source i hi
  have hk' := M.refines.source k hk
  have hs := frameGerm_of_family (r := r) M.family (i.2,o) p (k := i.1) (z := j.e i.1 x) di
  have ht := frameGerm_of_family (r := r) M.family (k.2,o) p (k := k.1) (z := j.e k.1 x) dk
  have he := M.g_action pr i k x hi hk p di dk
  simp only [liftAt,M.refines.eq i,M.refines.eq k] at he
  have he' : A.R (M.g pr i k x p) (f.lift i.1 (i.2,o) p (j.e i.1 x)) =
      (f.lift k.1 (k.2,o) p ∘ j.e k.1 ∘ (j.e i.1).symm) (j.e i.1 x) := by
    rw [Function.comp_apply,Function.comp_apply,(j.e i.1).left_inv hi']
    exact he
  have heq := hs.adjoint pr hc (r p).property.1 (ht.reparam (j := j) hi' hk') he'
  rw [M.transition_eq pr i k x hi,M.refines.eq i,M.refines.eq k,M.refines.jac,
    ← map_smul]
  unfold coeff
  rw [heq]
  symm
  simpa only [inv_inv] using hc.adjoint_inverse (M.g pr i k x p)⁻¹
    (f.coeff i.1 (i.2,o) (j.e i.1 x,p))

end MovingFrames
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
