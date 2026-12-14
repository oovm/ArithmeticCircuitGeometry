//! Node-API boundary: requests and results only.

use acg::case::Case;
use wae::{CallContext, Error, JsValue, function, register_module};

#[function]
fn replay(ctx: CallContext) -> wae::Result<JsValue> {
    let raw = ctx.args().first().ok_or_else(|| Error::new("missing case JSON"))?.as_string()?;
    let case: Case = serde_json::from_str(&raw).map_err(|e| Error::new(e.to_string()))?;
    let result = acg::replay(&case).map_err(Error::new)?;
    let json = serde_json::to_string(&result).map_err(|e| Error::new(e.to_string()))?;
    ctx.env().string(&json)
}

#[function]
fn audit(ctx: CallContext) -> wae::Result<JsValue> {
    let result = acg::audit().map_err(Error::new)?;
    ctx.env().string(&result.to_string())
}

#[function]
fn figure(ctx: CallContext) -> wae::Result<JsValue> {
    let raw = ctx.args().first().ok_or_else(|| Error::new("missing figure request JSON"))?.as_string()?;
    #[derive(serde::Deserialize)]
    struct Request {
        id: String,
        cases: Vec<Case>,
    }
    let request: Request = serde_json::from_str(&raw).map_err(|e| Error::new(e.to_string()))?;
    let result = acg::figure::render(&request.id, &request.cases).map_err(Error::new)?;
    ctx.env().string(&result.to_string())
}

register_module![replay, audit, figure];
